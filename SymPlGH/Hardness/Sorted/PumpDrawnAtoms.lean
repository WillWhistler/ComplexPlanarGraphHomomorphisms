module

public import SymPlGH.Hardness.Sorted.PumpBitEdge
public import SymPlGH.Hardness.Sorted.ThreadPumpAtom
public import SymPlGH.Hardness.Sorted.CyclesClass
public import SymPlGH.Problem.CopyVertexGraph

/-!
# (Section 28): drawn atoms of the palette on the physical labels

Theorem 28.6: at a constraint the corresponding uncompressed
native tensor is put, and every port is joined to its variable by `P₀`. A drawing
of an atom over class tables becomes a drawn atom (`Pump.DrawnAtom`) once
every kind of edge is read by a physical label as its read constant times
the shore mask of the kind times the charged class table
(`drawnAtom_of_sided`), for drawings whose kinds run between the shores of
`ThreadPumpAtom.stdSides`: the core and its conjugate from the row shore to
the column shore, the column tie on the column shore and the block tie on
the row shore.

The star `eq3` is drawn as three edges of the label tie `P₀ = I_k ⊗ I ⊗ J_a`
from the ports to one private row vertex (`drawnEq3`): at the block `l`
its value is `w₀ w₁ a⁴ [x₀ = x₁ = x₂]`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.PumpCtor

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel Pump
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {e : ℕ}

/-- **A sided drawing is a drawn atom** over physical labels that read each
standard kind `j` (moved to the kind `κ j`) as its read constant times the
mask of the shores `stdSides j` times the charged class table. -/
theorem drawnAtom_of_sided {F : ExactFieldPresentation} {l r q : ℕ}
    {D : TwinPhaseCompletionData F l r q q} {w : Fin 2 → ℕ} (hw : ∀ s, w s ≠ 0) {k a d b : ℕ}
    {lab : Fin q ≃ Lab k e × Fin a} {tables₄ : Fin 4 → Matrix (Fin q) (Fin q) ℂ}
    {charge₄ : Fin 4 → ℤ} {cube : Fin d ≃ Cube e} {blk : Fin k} {f : Cycles.Tensor e}
    (h : ThreadPumpAtom.AtomDrawn D w lab (fun _ => ()) () tables₄ charge₄ ThreadPumpAtom.stdSides cube blk f)
    (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ) (κ : Fin 4 → Fin b)
    (hT : ∀ j, tables (κ j) = tables₄ j) (hC : ∀ j, charge (κ j) = charge₄ j)
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K) (readScale : Fin b → F.K)
    (hread : ∀ j x y, F.complexEmbedding (M (κ j) x y) =
      F.complexEmbedding (readScale (κ j)) *
        (if nativeColourTag x = (ThreadPumpAtom.stdSides j).1 ∧
            nativeColourTag y = (ThreadPumpAtom.stdSides j).2 then 1 else 0) *
          (((nativeAmplitude D x / nativeAmplitude D y) ^ charge (κ j) : ℂˣ) : ℂ) *
            tables (κ j) (D.quotientClass x) (D.quotientClass y)) :
    Nonempty (DrawnAtom D w lab (fun _ => ()) () tables charge cube blk 0 M readScale 4 f) := by
  obtain ⟨c, sig, Dr, har, htab, -, hside, hinc, hpc, hsides⟩ := h
  have hW : ((w 0 * w 1 : ℕ) : ℂ) ≠ 0 := by
    have := hw 0; have := hw 1; simp_all
  exact ⟨{ scale := ((w 0 * w 1 : ℕ) : ℂ) ^ c
           scale_ne := pow_ne_zero _ hW
           scale_mem := ⟨((w 0 * w 1 : ℕ) : F.K) ^ c, by rw [map_pow, map_natCast]⟩
           sig := sig
           arity := har
           table := htab
           drawing := Dr.transport (s₁ := ()) (fun _ => rfl) (fun _ => rfl) κ hT hC () (fun _ => rfl)
           single := fun _ => rfl
           portSide := hside
           incident := hinc
           portConnected := hpc
           reads := fun ε x y => by
             have h1 : Dr.side (Dr.graph.src ε) = (ThreadPumpAtom.stdSides (Dr.kind ε)).1 :=
               congrArg Prod.fst (hsides ε)
             have h2 : Dr.side (Dr.graph.dst ε) = (ThreadPumpAtom.stdSides (Dr.kind ε)).2 :=
               congrArg Prod.snd (hsides ε)
             change F.complexEmbedding (M (κ (Dr.kind ε)) x y) =
               F.complexEmbedding (readScale (κ (Dr.kind ε))) *
                 (if nativeColourTag x = Dr.side (Dr.graph.src ε) ∧
                     nativeColourTag y = Dr.side (Dr.graph.dst ε) then 1 else 0) *
                   (((nativeAmplitude D x / nativeAmplitude D y) ^ charge (κ (Dr.kind ε)) : ℂˣ) : ℂ) *
                     tables (κ (Dr.kind ε)) (D.quotientClass x) (D.quotientClass y)
             rw [h1, h2]
             exact hread _ x y }⟩

/-! ### The star `eq3` -/

/-- The sum over a colour of the product of three indicators is the
indicator of equality. -/
theorem sum_prod_three_indicator {α : Type} [Fintype α] (g : Fin 3 → α) :
    (∑ z, ∏ p, (if g p = z then (1 : ℂ) else 0)) =
      if g 0 = g 1 ∧ g 1 = g 2 then 1 else 0 := by
  simp only [Fin.prod_univ_three]
  by_cases h01 : g 0 = g 1
  · by_cases h12 : g 1 = g 2
    · rw [ite_eq_left (show g 0 = g 1 ∧ g 1 = g 2 from ⟨h01, h12⟩), Finset.sum_eq_single (g 0)]
      · simp [h01, h12]
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · rw [ite_eq_right (show ¬(g 0 = g 1 ∧ g 1 = g 2) from fun h => h12 h.2)]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : g 1 = c <;> by_cases h2 : g 2 = c <;> simp_all
  · rw [ite_eq_right (show ¬(g 0 = g 1 ∧ g 1 = g 2) from fun h => h01 h.1)]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h0 : g 0 = c <;> by_cases h1 : g 1 = c <;> simp_all

/-- The signature of the star of three label-tie edges at one private
vertex of the row shore, at every block. -/
def eq3Sig {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    (w : Fin 2 → ℕ) {k a d b : ℕ} (lab : Fin q ≃ Lab k e × Fin a)
    (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ) (cube : Fin d ≃ Cube e)
    (j : Fin b) : SymPlGH.Statement.Signature (Fin k → ℂ) d where
  arity := 3
  table x l := ∑ u : Fin 3 → Fin a,
    typedWeightedValue (copyVertexGraph 3) (fun ε => tables ((fun _ => j) ε)) (fun _ : Fin q => ())
      (fun _ => ())
      (fun v => phaseMoment D w ((fun _ : Unit => (0 : Fin 2)) v)
        (MultiGraph.chargeDivergence (copyVertexGraph 3) (fun ε => charge ((fun _ => j) ε)) (.inr v)))
      (fun p => lab.symm ((l, cube (x p)), u p))

/-- The equality signature reads as `eq3` on the cube colours. -/
theorem eq3Sig_table {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    (w : Fin 2 → ℕ) (hwid : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
    {k a d b : ℕ} (lab : Fin q ≃ Lab k e × Fin a)
    (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ) (cube : Fin d ≃ Cube e)
    (j : Fin b) (hT : tables j = fun c c' => if (lab c).1 = (lab c').1 then 1 else 0)
    (hC : charge j = 0) (blk : Fin k) (x : Fin 3 → Fin d) :
    (eq3Sig D w lab tables charge cube j).table x blk =
      (((w 0 * w 1 : ℕ) : ℂ) * (a : ℂ) ^ 4) * Cycles.eq3 (List.ofFn fun p => cube (x p)) := by
  have hdiv : ∀ v : Unit, MultiGraph.chargeDivergence (copyVertexGraph 3)
      (fun _ => charge j) (.inr v) = 0 := fun v =>
    chargeDivergence_of_zero (copyVertexGraph 3) (fun _ => charge j) (.inr v) (fun _ => hC)
  have hmom : ∀ v : Unit, phaseMoment D w 0
      (MultiGraph.chargeDivergence (copyVertexGraph 3) (fun _ => charge j) (.inr v)) =
        fun _ => ((w 0 * w 1 : ℕ) : ℂ) := fun v => by
    rw [hdiv v]
    exact phaseMoment_of_dvd D w hwid 0 (dvd_zero _)
  change (∑ u : Fin 3 → Fin a, typedWeightedValue (copyVertexGraph 3) (fun _ => tables j)
      (fun _ : Fin q => ()) (fun _ => ())
      (fun v => phaseMoment D w 0
        (MultiGraph.chargeDivergence (copyVertexGraph 3) (fun _ => charge j) (.inr v)))
      (fun p => lab.symm ((blk, cube (x p)), u p))) = _
  -- each term of the sum over `u`
  have term : ∀ u : Fin 3 → Fin a,
      typedWeightedValue (copyVertexGraph 3) (fun _ => tables j) (fun _ : Fin q => ())
        (fun _ => ())
        (fun v => phaseMoment D w 0
          (MultiGraph.chargeDivergence (copyVertexGraph 3) (fun _ => charge j) (.inr v)))
        (fun p => lab.symm ((blk, cube (x p)), u p)) =
      ((w 0 * w 1 : ℕ) : ℂ) * (a : ℂ) *
        (if cube (x 0) = cube (x 1) ∧ cube (x 1) = cube (x 2) then 1 else 0) := by
    intro u
    rw [typedWeightedValue_single (copyVertexGraph 3) _ _ _ () (fun _ => rfl) (fun _ => rfl)]
    simp only [Fintype.prod_unique]
    simp only [hmom]
    rw [← Finset.mul_sum, mul_assoc]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    -- the sum over the colour of the private vertex
    have e1 : ∀ τ : Unit → Fin q, (∏ ε : Fin 3, tables j
        (Sum.elim (fun p => lab.symm ((blk, cube (x p)), u p)) τ ((copyVertexGraph 3).src ε))
        (Sum.elim (fun p => lab.symm ((blk, cube (x p)), u p)) τ ((copyVertexGraph 3).dst ε))) =
        ∏ p : Fin 3, (if (blk, cube (x p)) = (lab (τ ())).1 then (1 : ℂ) else 0) := by
      intro τ
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [copyVertexGraph, Sum.elim_inl, Sum.elim_inr, hT, Equiv.apply_symm_apply]
    refine (Finset.sum_congr rfl fun τ _ => e1 τ).trans ?_
    have key : (∑ c : Fin q, ∏ p : Fin 3, if (blk, cube (x p)) = (lab c).1 then (1 : ℂ) else 0) =
        (a : ℂ) * (if cube (x 0) = cube (x 1) ∧ cube (x 1) = cube (x 2) then 1 else 0) := by
      rw [Fintype.sum_equiv lab
        (fun c => ∏ p : Fin 3, if (blk, cube (x p)) = (lab c).1 then (1 : ℂ) else 0)
        (fun z => ∏ p : Fin 3, if (blk, cube (x p)) = z.1 then (1 : ℂ) else 0) (fun c => rfl)]
      rw [Fintype.sum_prod_type]
      have inner : ∀ z : Lab k e, (∑ _u : Fin a,
          ∏ p : Fin 3, if (blk, cube (x p)) = (z, _u).1 then (1 : ℂ) else 0) =
          (a : ℂ) * ∏ p : Fin 3, if (blk, cube (x p)) = z then (1 : ℂ) else 0 := fun z => by
        rw [Fintype.sum_congr _ (fun _ => ∏ p : Fin 3, if (blk, cube (x p)) = z then (1 : ℂ) else 0)
          (fun _ => rfl), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (Finset.sum_congr rfl fun z _ => inner z).trans ?_
      rw [← Finset.mul_sum]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      rw [show (if cube (x 0) = cube (x 1) ∧ cube (x 1) = cube (x 2) then (1 : ℂ) else 0) =
          if (blk, cube (x 0)) = (blk, cube (x 1)) ∧ (blk, cube (x 1)) = (blk, cube (x 2))
            then 1 else 0 by simp only [Prod.mk.injEq, true_and]]
      convert sum_prod_three_indicator (fun p => (blk, cube (x p)))
    convert key using 1
    convert Fintype.sum_equiv (Equiv.funUnique Unit (Fin q))
      (fun τ : Unit → Fin q => ∏ p : Fin 3, if (blk, cube (x p)) = (lab (τ ())).1 then (1 : ℂ) else 0)
      (fun c => ∏ p : Fin 3, if (blk, cube (x p)) = (lab c).1 then (1 : ℂ) else 0) (fun τ => rfl)
  rw [Finset.sum_congr rfl fun u _ => term u]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Cycles.eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  ring

/-- **The star `eq3` as a drawn atom**: three label-tie edges from the
ports to one private vertex of the row shore. -/
def drawnEq3 {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    (w : Fin 2 → ℕ) (hw : ∀ s, w s ≠ 0)
    (hwid : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
    {k a d b : ℕ} (ha : a ≠ 0) (lab : Fin q ≃ Lab k e × Fin a)
    (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ) (cube : Fin d ≃ Cube e)
    (blk : Fin k) (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) F.K) (readScale : Fin b → F.K)
    (j : Fin b) (hT : tables j = fun c c' => if (lab c).1 = (lab c').1 then 1 else 0)
    (hC : charge j = 0)
    (hread : ∀ x y, F.complexEmbedding (M j x y) = F.complexEmbedding (readScale j) *
      (if nativeColourTag x = 0 ∧ nativeColourTag y = 0 then 1 else 0) *
        tables j (D.quotientClass x) (D.quotientClass y)) :
    DrawnAtom D w lab (fun _ => ()) () tables charge cube blk 0 M readScale 3 Cycles.eq3 where
  scale := ((w 0 * w 1 : ℕ) : ℂ) * (a : ℂ) ^ 4
  scale_ne := by
    have := hw 0; have := hw 1
    simp_all
  scale_mem := ⟨((w 0 * w 1 : ℕ) : F.K) * (a : F.K) ^ 4, by
    rw [map_mul, map_pow, map_natCast, map_natCast]⟩
  sig := eq3Sig D w lab tables charge cube j
  arity := rfl
  table x := eq3Sig_table D w hwid lab tables charge cube j hT hC blk x
  drawing := {
    V := Unit
    E := Fin 3
    graph := copyVertexGraph 3
    drawing := copyVertexOrderedDrawing 3
    kind := fun _ => j
    sort := fun _ => ()
    side := fun _ => 0
    portBalanced := fun p => by
      exact Dvd.intro 0 (by
        rw [mul_zero]
        exact (chargeDivergence_of_zero (copyVertexGraph 3) (fun _ => charge j) (Sum.inl p)
          (fun _ => hC)).symm)
    value := fun l x => rfl }
  single := fun _ => rfl
  portSide := fun _ => rfl
  incident := fun v => ⟨(0 : Fin 3), Or.inr rfl⟩
  portConnected := fun v => ⟨((0 : Fin 3) : Fin (eq3Sig D w lab tables charge cube j).arity),
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨(0 : Fin 3), rfl, rfl⟩)⟩
  reads := fun ε x y => by
    simp only [hC, zpow_zero, Units.val_one, mul_one]
    exact hread x y

end SymPlGH.Hardness.Sorted.PumpCtor
