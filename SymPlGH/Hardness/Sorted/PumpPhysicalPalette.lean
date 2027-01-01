module

public import SymPlGH.Hardness.Sorted.PumpAtomData
public import SymPlGH.Problem.HolantRootedValue
public import SymPlGH.Problem.Ordered.OrderedBoundaryRim

/-!
# (Section 28): the physical atoms

See Section 28. A drawn atom of a `PumpAtomData` is read on the
native colours as the boundary value of its drawing over the physical
labels, with a rim of block ties between consecutive ports
(`physSignature`). The rim makes the physical atom vanish unless all its
ports share one block; it is a `BinaryDrawing` over the physical labels
(`physDrawing`), the datum of the planar compiler. On ports in the block
`l₀` of the ports' shore its value, times the widths of the private
vertices, is the class-level weighted value of the drawing at the classes
of the ports (`physSignature_eq_typedWeightedValue`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.HolantNetwork
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation} {e : ℕ}
  {pal : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal) {n : ℕ} {f : Cycles.Tensor e}

/-- A drawn atom of the data. -/
abbrev PumpAtomData.Atom (n : ℕ) (f : Cycles.Tensor e) :=
  DrawnAtom P.D P.w P.lab P.tag P.s₀ P.tables P.charge P.cube P.l₀ P.tag₀ P.M P.readScale n f

variable (A : P.Atom n f)

/-- **The physical atom**: the boundary value of the drawing with its rim
of block ties over the physical labels. -/
def physSignature : SymPlGH.Statement.Signature F.K (P.l + P.r) where
  arity := A.sig.arity
  table z := boundaryGraphValue (rimGraph A.drawing.graph)
    (fun ε => P.M (Sum.elim A.drawing.kind (fun _ => P.blockTieLabel) ε)) (fun _ => 1) z

/-- The physical atom is drawn over the physical labels. -/
def physDrawing : BinaryDrawing (RingHom.id F.K) P.M (Equiv.refl _) (physSignature P A) where
  V := A.drawing.V
  E := A.drawing.E ⊕ Fin (A.sig.arity - 1)
  graph := rimGraph A.drawing.graph
  drawing := A.drawing.drawing.rim
  kind := Sum.elim A.drawing.kind (fun _ => P.blockTieLabel)
  value _ := rfl

/-- A colour in the base block carries the base tag. -/
theorem PumpAtomData.tag_of_blockOf {x : Fin (P.l + P.r)} (hx : P.blockOf x = .inl P.l₀) :
    nativeColourTag x = P.tag₀ := by
  rw [P.blockOf_eq] at hx
  by_contra hne
  simp only [hne, ↓reduceIte] at hx
  cases hx

/-- **The physical atom at ports of the block `l₀`** is, times the widths
of the private vertices, the class-level weighted value of its drawing. -/
theorem physSignature_eq_typedWeightedValue (z : Fin A.sig.arity → Fin (P.l + P.r))
    (hz : ∀ p, P.blockOf (z p) = .inl P.l₀) :
    (∏ v, (P.w (1 - A.drawing.side (.inr v)) : ℂ)) * F.complexEmbedding ((physSignature P A).table z) =
      F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε)) * typedWeightedValue A.drawing.graph (fun ε => P.tables (A.drawing.kind ε)) P.tag A.drawing.sort
        (fun v => phaseMoment P.D P.w (A.drawing.side (.inr v))
          (MultiGraph.chargeDivergence A.drawing.graph (fun ε => P.charge (A.drawing.kind ε)) (.inr v)))
        (P.D.quotientClass ∘ z) := by
  have hw : (fun ε => P.M (Sum.elim A.drawing.kind (fun _ => P.blockTieLabel) ε)) =
      Sum.elim (fun ε => P.M (A.drawing.kind ε)) (fun _ : Fin (A.sig.arity - 1) => P.M P.blockTieLabel) := by
    funext x
    rcases x <;> rfl
  have hrim : (physSignature P A).table z =
      boundaryGraphValue A.drawing.graph (fun ε => P.M (A.drawing.kind ε)) (fun _ => 1) z := by
    change boundaryGraphValue (rimGraph A.drawing.graph) _ (fun _ => 1) z = _
    rw [hw, boundaryGraphValue_rim]
    rw [Finset.prod_eq_one, one_mul]
    intro i _
    rw [P.blockTie, hz, hz]
    simp
  let M' : Fin P.b → Matrix (Fin (P.l + P.r)) (Fin (P.l + P.r)) F.K :=
    fun j => Matrix.of fun x y => (P.readScale j)⁻¹ * P.M j x y
  have hsc : boundaryGraphValue A.drawing.graph (fun ε => P.M (A.drawing.kind ε)) (fun _ => 1) z =
      (∏ ε, P.readScale (A.drawing.kind ε)) *
        boundaryGraphValue A.drawing.graph (fun ε => M' (A.drawing.kind ε)) (fun _ => 1) z := by
    unfold boundaryGraphValue
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Finset.prod_const_one, one_mul, M', Matrix.of_apply]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ε _ => ?_
    rw [← mul_assoc, mul_inv_cancel₀ (P.readScale_ne _), one_mul]
  have hM' : ∀ ε x y, F.complexEmbedding (M' (A.drawing.kind ε) x y) =
      (if nativeColourTag x = A.drawing.side (A.drawing.graph.src ε) ∧
          nativeColourTag y = A.drawing.side (A.drawing.graph.dst ε) then 1 else 0) *
        (((nativeAmplitude P.D x / nativeAmplitude P.D y) ^ P.charge (A.drawing.kind ε) : ℂˣ) : ℂ) *
          P.tables (A.drawing.kind ε) (P.D.quotientClass x) (P.D.quotientClass y) := by
    intro ε x y
    have hne : F.complexEmbedding (P.readScale (A.drawing.kind ε)) ≠ 0 :=
      (map_ne_zero _).mpr (P.readScale_ne _)
    simp only [M', Matrix.of_apply, map_mul, map_inv₀, A.reads ε x y]
    field_simp
  rw [hrim, hsc, map_mul, mul_left_comm,
    drawnPhysical_eq_typedWeightedValue P.D P.w A.drawing.graph A.drawing.kind M' P.tables
    P.charge A.drawing.side hM' A.incident z
    (fun p => (P.tag_of_blockOf (hz p)).trans (A.portSide p).symm)
    A.drawing.portBalanced P.tag A.drawing.sort P.s₀ P.htag A.single]

/-- The colours of the block `l₀` on the ports' shore. -/
abbrev PumpAtomData.BlockColour := {x : Fin (P.l + P.r) // P.blockOf x = .inl P.l₀}

/-- The cube colour of a colour of the block. -/
def PumpAtomData.cubeColour (x : P.BlockColour) : Fin P.d :=
  P.cube.symm (P.lab (P.D.quotientClass x.1)).1.2

/-- The number of colours of the block with a given class and cube colour. -/
theorem PumpAtomData.count_block (c : Fin P.q) (y : Fin P.d) :
    (∑ x : P.BlockColour, if P.D.quotientClass x.1 = c ∧
      P.cube.symm (P.lab (P.D.quotientClass x.1)).1.2 = y then (1 : ℂ) else 0) =
      if (P.lab c).1 = (P.l₀, P.cube y) then (P.w P.tag₀ : ℂ) else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => P.blockOf x = .inl P.l₀) (by simp)
    (fun x => if P.D.quotientClass x = c ∧
      P.cube.symm (P.lab (P.D.quotientClass x)).1.2 = y then (1 : ℂ) else 0), Finset.sum_filter]
  have hsplit : ∀ x : Fin (P.l + P.r),
      (if P.blockOf x = .inl P.l₀ then
        (if P.D.quotientClass x = c ∧ P.cube.symm (P.lab (P.D.quotientClass x)).1.2 = y
          then (1 : ℂ) else 0) else 0) =
      (if (P.lab c).1 = (P.l₀, P.cube y) then (1 : ℂ) else 0) *
        (if nativeColourTag x = P.tag₀ ∧ P.D.quotientClass x = c then 1 else 0) := by
    intro x
    rw [P.blockOf_eq]
    by_cases ht : nativeColourTag x = P.tag₀
    · by_cases hc : P.D.quotientClass x = c
      · subst hc
        have hiff : ((P.lab (P.D.quotientClass x)).1.1 = P.l₀ ∧
            P.cube.symm (P.lab (P.D.quotientClass x)).1.2 = y) ↔
            (P.lab (P.D.quotientClass x)).1 = (P.l₀, P.cube y) := by
          constructor
          · rintro ⟨h1, h2⟩
            refine Prod.ext h1 ?_
            rw [← h2, Equiv.apply_symm_apply]
          · intro h
            refine ⟨congrArg Prod.fst h, ?_⟩
            rw [show (P.lab (P.D.quotientClass x)).1.2 = P.cube y from congrArg Prod.snd h,
              Equiv.symm_apply_apply]
        by_cases hl : (P.lab (P.D.quotientClass x)).1 = (P.l₀, P.cube y)
        · have := hiff.mpr hl
          simp [ht, hl]
        · have : ¬ ((P.lab (P.D.quotientClass x)).1.1 = P.l₀ ∧
              P.cube.symm (P.lab (P.D.quotientClass x)).1.2 = y) := fun h => hl (hiff.mp h)
          by_cases h1 : (P.lab (P.D.quotientClass x)).1.1 = P.l₀
          · simp [ht, hl, h1]
            intro h2
            exact this ⟨h1, h2⟩
          · simp [ht, hl, h1]
      · simp [ht, hc]
    · simp [ht]
  simp only [hsplit, ← Finset.mul_sum]
  have hw : (∑ x : Fin (P.l + P.r),
      (if nativeColourTag x = P.tag₀ ∧ P.D.quotientClass x = c then (1 : ℂ) else 0)) =
      (P.w P.tag₀ : ℂ) := by
    have hcard : Fintype.card {x : crossDomains P.l P.r P.tag₀ // P.D.quotientClass x.val = c} =
        (Finset.univ.filter fun x : Fin (P.l + P.r) =>
          nativeColourTag x = P.tag₀ ∧ P.D.quotientClass x = c).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨(nativeColourTag_eq_iff _ _).mpr x.property, hx⟩
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x, (nativeColourTag_eq_iff _ _).mp hx.1⟩, by simpa using hx.2, rfl⟩
    rw [Finset.sum_boole, ← hcard, ← Nat.card_eq_fintype_card, P.widths]
  rw [hw]
  split_ifs <;> simp

/-- **The compression of a physical atom** (Theorem 28.6): summed over the
colours of the block with given cube colours, the physical atom, times the
widths of its private vertices, is the drawn signature at the block `l₀`
times the width of the ports' shore to the power of the arity. -/
theorem physSignature_compress (y : Fin A.sig.arity → Fin P.d) :
    ∑ z : Fin A.sig.arity → P.BlockColour,
      (if ∀ p, P.cube.symm (P.lab (P.D.quotientClass (z p).1)).1.2 = y p then (1 : ℂ) else 0) *
        ((∏ v, (P.w (1 - A.drawing.side (.inr v)) : ℂ)) *
          F.complexEmbedding ((physSignature P A).table fun p => (z p).1)) =
      F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε)) *
        ((P.w P.tag₀ : ℂ) ^ A.sig.arity * A.sig.table y P.l₀) := by
  set g : (Fin A.sig.arity → Fin P.q) → ℂ := fun c =>
    typedWeightedValue A.drawing.graph (fun ε => P.tables (A.drawing.kind ε)) P.tag A.drawing.sort
      (fun v => phaseMoment P.D P.w (A.drawing.side (.inr v))
        (MultiGraph.chargeDivergence A.drawing.graph (fun ε => P.charge (A.drawing.kind ε)) (.inr v)))
      c with hg
  -- the physical atoms are the class values
  have h1 : ∀ z : Fin A.sig.arity → P.BlockColour,
      (∏ v, (P.w (1 - A.drawing.side (.inr v)) : ℂ)) *
          F.complexEmbedding ((physSignature P A).table fun p => (z p).1) =
        ∑ c : Fin A.sig.arity → Fin P.q,
          (∏ p, if P.D.quotientClass (z p).1 = c p then (1 : ℂ) else 0) *
            (F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε)) * g c) := by
    intro z
    refine (physSignature_eq_typedWeightedValue P A (fun p => (z p).1) (fun p => (z p).2)).trans ?_
    rw [Finset.sum_eq_single (fun p => P.D.quotientClass (z p).1)]
    · simp [hg, Function.comp_def]
    · intro c _ hc
      obtain ⟨p, hp⟩ : ∃ p, P.D.quotientClass (z p).1 ≠ c p := by
        by_contra hcon
        push Not at hcon
        exact hc (funext fun p => (hcon p).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp]), zero_mul]
    · simp
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- the fibres of the classes
  have h2 : ∀ c : Fin A.sig.arity → Fin P.q,
      ∑ z : Fin A.sig.arity → P.BlockColour,
        (if ∀ p, P.cube.symm (P.lab (P.D.quotientClass (z p).1)).1.2 = y p then (1 : ℂ) else 0) *
          ((∏ p, if P.D.quotientClass (z p).1 = c p then (1 : ℂ) else 0) *
            (F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε)) * g c)) =
        (∏ p, if (P.lab (c p)).1 = (P.l₀, P.cube (y p)) then (P.w P.tag₀ : ℂ) else 0) *
          (F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε)) * g c) := by
    intro c
    have hz : ∀ z : Fin A.sig.arity → P.BlockColour,
        (if ∀ p, P.cube.symm (P.lab (P.D.quotientClass (z p).1)).1.2 = y p then (1 : ℂ) else 0) *
          ((∏ p, if P.D.quotientClass (z p).1 = c p then (1 : ℂ) else 0) *
            (F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε)) * g c)) =
        (∏ p, if P.D.quotientClass (z p).1 = c p ∧
          P.cube.symm (P.lab (P.D.quotientClass (z p).1)).1.2 = y p then (1 : ℂ) else 0) *
          (F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε)) * g c) := by
      intro z
      rw [← mul_assoc]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      rw [Finset.prod_boole, Finset.prod_boole]
      simp only [Finset.mem_univ, true_implies]
      split_ifs <;> simp_all [forall_and]
      rename_i h1 h2
      obtain ⟨p, hp⟩ := h1
      exact hp ((h2.1 p) ▸ h2.2 p)
    simp only [hz, ← Finset.sum_mul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [← Fintype.prod_sum (fun p (x : P.BlockColour) => if P.D.quotientClass x.1 = c p ∧
      P.cube.symm (P.lab (P.D.quotientClass x.1)).1.2 = y p then (1 : ℂ) else 0)]
    exact Finset.prod_congr rfl fun p _ => P.count_block (c p) (y p)
  simp only [h2]
  simp only [mul_left_comm _ (F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε))),
    ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  -- the classes with prescribed labels
  rw [A.drawing.value P.l₀ y, Finset.mul_sum]
  have h3 : ∀ c : Fin A.sig.arity → Fin P.q,
      (∏ p, if (P.lab (c p)).1 = (P.l₀, P.cube (y p)) then (P.w P.tag₀ : ℂ) else 0) * g c =
        (P.w P.tag₀ : ℂ) ^ A.sig.arity *
          ((if ∀ p, (P.lab (c p)).1 = (P.l₀, P.cube (y p)) then (1 : ℂ) else 0) * g c) := by
    intro c
    rw [Finset.prod_ite_zero]
    by_cases hc : ∀ p, (P.lab (c p)).1 = (P.l₀, P.cube (y p))
    · simp [hc]
    · simp [hc]
  simp only [h3, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  -- reindex the classes by their labels
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin A.sig.arity)) P.lab.symm).sum_comp]
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.refl_symm,
    Equiv.apply_symm_apply, id_eq]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin A.sig.arity) _ _).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply]
  rw [Finset.sum_eq_single (fun p => (P.l₀, P.cube (y p)))]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hg, one_mul, ↓reduceIte, implies_true]
    rfl
  · intro L _ hL
    refine Finset.sum_eq_zero fun u _ => ?_
    have : ¬ ∀ p, L p = (P.l₀, P.cube (y p)) := fun h => hL (funext h)
    simp [this]
  · simp

end SymPlGH.Hardness.Sorted.Pump
