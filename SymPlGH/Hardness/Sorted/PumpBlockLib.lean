module

public import SymPlGH.Hardness.Sorted.BlockLibrary
public import SymPlGH.Hardness.Sorted.PumpFinalAccess
public import SymPlGH.Hardness.Sorted.CyclesDrawn

/-!
# Theorem 28.6: the block library of a drawn palette

Theorem 28.6. The physical labels of the data of a drawn palette
form a block setting (`PumpAtomData.blockSetting`): the colours of the
ports' shore carry the block of their label, the colours of the root block
are numbered by their cube colour with fibres of size `a w`, the cup is the
label tie `P₀` and the tie is the block tie `E`. Every drawn atom, with a
pendant `P₀` at each port, is a value of the block library reading the
atom (`PumpAtomData.drawn_of_atom`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.Hardness.Ordinary SymPlGH.HolantNetwork
open SymPlGH.Hardness.Sorted.PumpCtor
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation} {e : ℕ}
  {pal : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal)

/-- The block of a colour of the ports' shore. -/
def PumpAtomData.rowBlock (x : Fin (P.l + P.r)) : Option (Fin P.k) :=
  if nativeColourTag x = P.tag₀ then some (P.lab (P.D.quotientClass x)).1.1 else none

/-- The cube colour of a colour. -/
def PumpAtomData.cubeOf (x : Fin (P.l + P.r)) : Cube e := (P.lab (P.D.quotientClass x)).1.2

/-- A colour has row block `β` exactly when it has the base tag and its label has block `β`. -/
theorem PumpAtomData.rowBlock_eq_some_iff (x : Fin (P.l + P.r)) (β : Fin P.k) :
    P.rowBlock x = some β ↔ nativeColourTag x = P.tag₀ ∧ (P.lab (P.D.quotientClass x)).1.1 = β := by
  unfold PumpAtomData.rowBlock
  split_ifs with h <;> simp [h]

/-- A colour lies in block `β` exactly when its row block is `β`. -/
theorem PumpAtomData.blockOf_eq_inl_iff (x : Fin (P.l + P.r)) (β : Fin P.k) :
    P.blockOf x = .inl β ↔ P.rowBlock x = some β := by
  rw [P.blockOf_eq, P.rowBlock_eq_some_iff]
  split_ifs with h <;> simp [h]

/-- Each cube label has `a · w` colours in the base block with the base tag. -/
theorem PumpAtomData.fibre (z : Cube e) :
    (Finset.univ.filter fun x => P.rowBlock x = some P.l₀ ∧ P.cubeOf x = z).card = P.a * P.w P.tag₀ := by
  have hclass : ∀ c : Fin P.q,
      (Finset.univ.filter fun x : Fin (P.l + P.r) => nativeColourTag x = P.tag₀ ∧
        P.D.quotientClass x = c).card = P.w P.tag₀ := by
    intro c
    rw [← P.widths P.tag₀ c, Nat.card_eq_fintype_card]
    symm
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
  have hlabel : (Finset.univ.filter fun c : Fin P.q => (P.lab c).1 = (P.l₀, z)).card = P.a := by
    have h : (Finset.univ.filter fun c : Fin P.q => (P.lab c).1 = (P.l₀, z)).card =
        (Finset.univ : Finset (Fin P.a)).card := by
      refine Finset.card_bij (fun c _ => (P.lab c).2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro c hc c' hc' h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
        apply P.lab.injective
        exact Prod.ext (hc.trans hc'.symm) h
      · intro u _
        exact ⟨P.lab.symm ((P.l₀, z), u), by simp, by simp⟩
    rw [h, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_eq_sum_card_fiberwise (f := P.D.quotientClass) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ c : Fin P.q,
      ((Finset.univ.filter fun x => P.rowBlock x = some P.l₀ ∧ P.cubeOf x = z).filter
        fun x => P.D.quotientClass x = c).card =
      if (P.lab c).1 = (P.l₀, z) then P.w P.tag₀ else 0 := by
    intro c
    split_ifs with hc
    · rw [← hclass c]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P.rowBlock_eq_some_iff,
        PumpAtomData.cubeOf]
      constructor
      · rintro ⟨⟨⟨h1, -⟩, -⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        subst h3
        exact ⟨⟨⟨h1, congrArg Prod.fst hc⟩, congrArg Prod.snd hc⟩, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hxc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P.rowBlock_eq_some_iff,
        PumpAtomData.cubeOf] at hx
      subst hxc
      exact hc (Prod.ext hx.1.2 hx.2)
  rw [Finset.sum_congr rfl fun c _ => hfib c, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, hlabel]

/-- **The block setting of a drawn palette**, when the label tie vanishes
off the ports' shore. -/
def PumpAtomData.blockSetting (ha : P.a ≠ 0)
    (cupOff : ∀ x y, ¬ (nativeColourTag x = P.tag₀ ∧ nativeColourTag y = P.tag₀) →
      P.M P.labelTieLabel x y = 0) :
    BlockSetting (Fin (P.l + P.r)) (Cube e) (Fin P.k) F.K where
  b := P.b
  M := P.M
  rowBlock := P.rowBlock
  κ := P.cubeOf
  l₀ := P.l₀
  N := P.a * P.w P.tag₀
  N_pos := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero (P.w_ne _))
  fibre z := by convert P.fibre z
  cup := P.labelTieLabel
  cup_local x y hne := by
    by_cases h : nativeColourTag x = P.tag₀ ∧ nativeColourTag y = P.tag₀
    · rw [P.labelTie x y h.1 h.2] at hne
      have heq : (P.lab (P.D.quotientClass x)).1 = (P.lab (P.D.quotientClass y)).1 := by
        by_contra hc; exact hne (ite_eq_right hc)
      unfold PumpAtomData.rowBlock
      rw [ite_eq_left h.1, ite_eq_left h.2, congrArg Prod.fst heq]
      exact ⟨rfl, by simp⟩
    · exact absurd (cupOff x y h) hne
  cup_read x y hx hy := by
    rw [P.rowBlock_eq_some_iff] at hx hy
    rw [P.labelTie x y hx.1 hy.1]
    unfold PumpAtomData.cubeOf
    by_cases hk : (P.lab (P.D.quotientClass x)).1.2 = (P.lab (P.D.quotientClass y)).1.2
    · rw [ite_eq_left (Prod.ext (hx.2.trans hy.2.symm) hk), ite_eq_left hk]
    · rw [ite_eq_right (fun hc => hk (congrArg Prod.snd hc)), ite_eq_right hk]
  cup_bool x y := by
    by_cases h : nativeColourTag x = P.tag₀ ∧ nativeColourTag y = P.tag₀
    · rw [P.labelTie x y h.1 h.2]
      split_ifs <;> simp
    · exact Or.inl (cupOff x y h)
  cup_symm x y := by
    by_cases h : nativeColourTag x = P.tag₀ ∧ nativeColourTag y = P.tag₀
    · rw [P.labelTie x y h.1 h.2, P.labelTie y x h.2 h.1]
      by_cases hc : (P.lab (P.D.quotientClass x)).1 = (P.lab (P.D.quotientClass y)).1
      · rw [ite_eq_left hc, ite_eq_left hc.symm]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc h'.symm)]
    · rw [cupOff x y h, cupOff y x (fun h' => h ⟨h'.2, h'.1⟩)]
  tie := P.blockTieLabel
  tie_local x y hx hy hne := by
    rw [P.blockTie] at hne
    have hb : P.blockOf x = P.blockOf y := by
      by_contra hb; exact hne (ite_eq_right hb)
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.mp hx
    obtain ⟨β', hβ'⟩ := Option.ne_none_iff_exists'.mp hy
    have hβ₁ := (P.blockOf_eq_inl_iff x β).mpr hβ
    have hβ₂ := (P.blockOf_eq_inl_iff y β').mpr hβ'
    rw [hβ₁, hβ₂] at hb
    rw [hβ, hβ', Sum.inl.inj hb]
  tie_read x y hx hy := by
    rw [← P.blockOf_eq_inl_iff] at hx hy
    rw [P.blockTie, hx, hy, ite_eq_left rfl]

section Atoms

variable (ha : P.a ≠ 0)
  (cupOff : ∀ x y, ¬ (nativeColourTag x = P.tag₀ ∧ nativeColourTag y = P.tag₀) →
    P.M P.labelTieLabel x y = 0)

/-- The rim of block ties makes consecutive ports share their block. -/
theorem physSignature_rows {n : ℕ} {f : Cycles.Tensor e} (A : P.Atom n f)
    (x : Fin A.sig.arity → Fin (P.l + P.r)) (hx : (physSignature P A).table x ≠ 0)
    (hrow : ∀ p, P.rowBlock (x p) ≠ none) (p p' : Fin A.sig.arity) :
    P.rowBlock (x p) = P.rowBlock (x p') := by
  have hw' : (fun ε => P.M (Sum.elim A.drawing.kind (fun _ => P.blockTieLabel) ε)) =
      Sum.elim (fun ε => P.M (A.drawing.kind ε)) (fun _ : Fin (A.sig.arity - 1) => P.M P.blockTieLabel) := by
    funext x
    rcases x <;> rfl
  change boundaryGraphValue (rimGraph A.drawing.graph) _ (fun _ => 1) x ≠ 0 at hx
  rw [hw', boundaryGraphValue_rim] at hx
  have hties := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hx)
  have step : ∀ i : Fin (A.sig.arity - 1),
      P.rowBlock (x (Fisher.pathSource i)) = P.rowBlock (x (Fisher.pathTarget i)) := by
    intro i
    have ht := hties i (Finset.mem_univ i)
    rw [P.blockTie] at ht
    have hb : P.blockOf (x (Fisher.pathSource i)) = P.blockOf (x (Fisher.pathTarget i)) := by
      by_contra hb; exact ht (ite_eq_right hb)
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.mp (hrow (Fisher.pathSource i))
    obtain ⟨β', hβ'⟩ := Option.ne_none_iff_exists'.mp (hrow (Fisher.pathTarget i))
    rw [(P.blockOf_eq_inl_iff _ β).mpr hβ, (P.blockOf_eq_inl_iff _ β').mpr hβ'] at hb
    rw [hβ, hβ', Sum.inl.inj hb]
  have all : ∀ j : ℕ, ∀ hj : j < A.sig.arity,
      P.rowBlock (x ⟨j, hj⟩) = P.rowBlock (x ⟨0, by omega⟩) := by
    intro j
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      exact (step ⟨j, by omega⟩).symm
  rw [all p.1 p.2, all p'.1 p'.2]

/-- **The physical atom with pendant cups reads the atom** on the legs of
the root block. -/
theorem sandwich_read {n : ℕ} {f : Cycles.Tensor e} (A : P.Atom n f)
    (y : Fin A.sig.arity → Fin (P.l + P.r)) (hy : ∀ p, P.rowBlock (y p) = some P.l₀) :
    F.complexEmbedding ((P.blockSetting ha cupOff).sandwich (physSignature P A).table y) =
      F.complexEmbedding (atomScalar P A) * f (List.ofFn fun p => P.cubeOf (y p)) := by
  let Bs := P.blockSetting ha cupOff
  let phys : (Fin A.sig.arity → Fin (P.l + P.r)) → F.K := (physSignature P A).table
  let W : ℂ := ∏ v, (P.w (1 - A.drawing.side (.inr v)) : ℂ)
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => by exact_mod_cast P.w_ne _
  have hs₀ : Bs.sandwich phys y = ∑ x : Fin A.sig.arity → Fin (P.l + P.r),
      if ∀ p, P.blockOf (x p) = .inl P.l₀ then
        (if ∀ p, P.cubeOf (x p) = P.cubeOf (y p) then phys x else 0) else 0 := by
    unfold BlockSetting.sandwich
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Bs.prod_cup_block y x hy]
    by_cases h1 : ∀ p, P.blockOf (x p) = .inl P.l₀
    · rw [ite_eq_left h1]
      by_cases h2 : ∀ p, P.cubeOf (x p) = P.cubeOf (y p)
      · rw [ite_eq_left h2, ite_eq_left (fun p => ⟨(P.blockOf_eq_inl_iff (x p) P.l₀).mp (h1 p), h2 p⟩),
          mul_one]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 fun p => (h p).2), mul_zero]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 fun p =>
          (P.blockOf_eq_inl_iff (x p) P.l₀).mpr (h p).1), mul_zero]
  have hsub := BlockSetting.sum_subtype_fun (fun c => P.blockOf c = .inl P.l₀)
    (fun x => if ∀ p, P.cubeOf (x p) = P.cubeOf (y p) then phys x else 0)
  beta_reduce at hsub
  have hs : Bs.sandwich phys y = ∑ z : Fin A.sig.arity → P.BlockColour,
      if ∀ p, P.cubeOf (z p).1 = P.cubeOf (y p) then phys (fun p => (z p).1) else 0 := by
    rw [hs₀, ← hsub]
  have hc := physSignature_compress P A (fun p => P.cube.symm (P.cubeOf (y p)))
  have htab := A.table (fun p => P.cube.symm (P.cubeOf (y p)))
  simp only [Equiv.apply_symm_apply] at htab
  rw [htab] at hc
  have hlhs : W * F.complexEmbedding (Bs.sandwich phys y) =
      F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε)) *
        ((P.w P.tag₀ : ℂ) ^ A.sig.arity * (A.scale * f (List.ofFn fun p => P.cubeOf (y p)))) := by
    refine Eq.trans ?_ hc
    rw [hs, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h1 h2 h2
    · rw [one_mul]; rfl
    · exact absurd (fun p => congrArg P.cube.symm (h1 p)) h2
    · exact absurd (fun p => P.cube.symm.injective (h2 p)) h1
    · rw [map_zero, mul_zero, zero_mul]
  change F.complexEmbedding (Bs.sandwich phys y) = _
  apply mul_left_cancel₀ hW
  rw [hlhs]
  have hsc := A.scale_mem.choose_spec
  unfold atomScalar
  simp only [map_mul, map_prod, map_pow, map_natCast, map_inv₀, hsc]
  field_simp
  have hWW : (W / ∏ v, (P.w (1 - A.drawing.side (.inr v)) : ℂ)) = 1 := div_self hW
  rw [mul_div_assoc, hWW, mul_one]

include ha in
/-- Every cube colour has a colour of the root block. -/
theorem exists_rootLift (z : Cube e) : ∃ x, P.rowBlock x = some P.l₀ ∧ P.cubeOf x = z := by
  have h := P.fibre z
  have hne : (Finset.univ.filter fun x => P.rowBlock x = some P.l₀ ∧ P.cubeOf x = z).Nonempty := by
    rw [← Finset.card_pos, h]
    exact Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero (P.w_ne _))
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- **Every drawn atom is drawn in the block library**: the physical atom
with its rim of block ties and a pendant label tie at every port. -/
theorem drawn_of_atom {n : ℕ} {f : Cycles.Tensor e} (A : P.Atom n f) :
    Cycles.Drawn F.complexEmbedding (P.blockSetting ha cupOff).blockLib n f := by
  let Bs := P.blockSetting ha cupOff
  let phys : (Fin A.sig.arity → Fin (P.l + P.r)) → F.K := (physSignature P A).table
  have hphys : phys ∈ Bs.PL A.sig.arity :=
    Bs.mem_PL_of_drawing (rimGraph A.drawing.graph) (Sum.elim A.drawing.kind (fun _ => P.blockTieLabel))
      A.drawing.drawing.rim
  have hmem := Bs.sandwich_mem hphys
  have hloc := Bs.sandwich_local phys (fun x hx hrow => physSignature_rows P A x hx hrow)
  choose lift hlift using exists_rootLift P ha
  let T : (Fin A.sig.arity → Cube e) → F.K := fun z => Bs.sandwich phys (lift ∘ z)
  have hread : ∀ z : Fin A.sig.arity → Cube e,
      F.complexEmbedding (T z) = F.complexEmbedding (atomScalar P A) * f (List.ofFn z) := by
    intro z
    have := sandwich_read P ha cupOff A (lift ∘ z) (fun p => (hlift (z p)).1)
    simp only [Function.comp_apply, (hlift _).2] at this
    exact this
  have hT : T ∈ Bs.blockLib.values A.sig.arity := by
    refine ⟨1, Bs.sandwich phys, hmem, hloc, fun y hy => ?_⟩
    apply F.complexEmbedding.injective
    rw [one_mul, hread]
    exact (sandwich_read P ha cupOff A y hy).symm
  have hne : F.complexEmbedding (atomScalar P A) ≠ 0 := (map_ne_zero _).mpr (atomScalar_ne P A)
  have hD : Cycles.Drawn F.complexEmbedding Bs.blockLib A.sig.arity f := by
    refine ⟨(atomScalar P A)⁻¹, T, hT, fun p => ?_⟩
    rw [hread, map_inv₀, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact hD.cast A.arity

end Atoms

end SymPlGH.Hardness.Sorted.Pump
