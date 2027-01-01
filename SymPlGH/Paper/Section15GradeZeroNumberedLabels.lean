module

public import SymPlGH.Paper.Section15StepsComponentsBuilt
public import SymPlGH.Paper.Section15StepsNeutral
public import SymPlGH.Paper.Section14StepsDualCarrier

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.30 (Step 5), the actions on the letters with the numbering adjoined: a label carried across a letter

With the numbering adjoined, the label of a later letter of a string is carried to the algebra of numberings
across the earlier letters by the passages of the list wire. For one wire `Z` that the list wire passes by `P`
(unitary on `N ⊗ Z`, the algebra of numberings with the support projection `1`), the label `γ_j(e_b)` moved
from the right of `Z` to its left is the sum of the labels `γ_j(e_a)` on the left beside the blocks `B_{b a}` of
the passage of the label wire through `Z`:

* `conj_rimg`: `P^* (1 ⊗ r_{γ_j(e_b)}) P = Σ_a r_{γ_j(e_a)} ⊗ B_{b a}`, `r` the right multiplications.
* `fineLetterCarrier`: a letter of a string of fine classes as a carrier of the fine code family (a dual letter by
  the mates of the passages); its passages are the passages `labelCross` of the label wires
  (`fineLetterCarrier_pass`).
* `numRead`: the label of the side `b` read at the place `k` of a string, with the number `j` at its leg,
  `Σ_x r_{γ_j(e_x)} ⊗ (label x read at k)`.
* `numRead_succ`: **the numbered label of a later letter is carried across the first letter**: at the place
  `k + 1` of `l :: L` it is `Σ_y P_l^* (1 ⊗ r_{γ_j(e_y)}) P_l ⊗ (label y read at k on L)`, `P_l` the passage of
  the list wire through the letter `l`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Paper.StepsNumberedAlgebra
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K}
  {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {W : NumWires A ι X J}
  {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **A label carried across a wire**: for a passage `P` of the list wire through `Z` with `P^* P = 1` (the
support projection of `N` being `1`) and checkerboard blocks `B` of the passage of the label wire `L_i`
through `Z`, `P^* (1 ⊗ r_{γ_j(e_b)}) P = Σ_a r_{γ_j(e_a)} ⊗ B_{b a}`. -/
theorem conj_rimg (L : ListPass A W id (fun _ => Equiv.refl _) (fun _ j => j) Z) (hO : A.O = 1) (iw : ι)
    (pm : CheckerboardBlockProjections (L.listWirePass iw)) (j : J iw) (b : X iw) :
    L.Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W.rimg iw j b) * L.Pn =
      ∑ a, W.rimg iw j a ⊗ₖ passageBlock (L.listWirePass iw) b a := by
  have hiso : L.Pnᴴ * L.Pn = 1 := by rw [L.iso, hO, Matrix.one_kronecker_one]
  have key : ∑ a, L.Pn * (W.rimg iw j a ⊗ₖ passageBlock (L.listWirePass iw) b a) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ W.rimg iw j b) * L.Pn := by
    have e : ∀ a, L.Pn * (W.rimg iw j a ⊗ₖ passageBlock (L.listWirePass iw) b a) =
        ∑ b', ((1 : Matrix Z Z ℂ) ⊗ₖ W.rimg iw j b') * L.Pn *
          ((1 : Matrix K K ℂ) ⊗ₖ (passageBlock (L.listWirePass iw) b' a * passageBlock (L.listWirePass iw) b a)) := by
      intro a
      have hk : W.rimg iw j a ⊗ₖ passageBlock (L.listWirePass iw) b a =
          (W.rimg iw j a ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ passageBlock (L.listWirePass iw) b a) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hk, ← Matrix.mul_assoc, pn_rimg_slot L iw j a, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [e]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b]
    · rw [← Matrix.mul_sum, ← SymPlGH.Paper.StepsNumbering.numKron_sum]
      have hs : ∑ a, passageBlock (L.listWirePass iw) b a * passageBlock (L.listWirePass iw) b a = 1 := by
        rw [← pm.rowSum b]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pm.columnProduct a b b, if_pos rfl]
      rw [hs, Matrix.one_kronecker_one, Matrix.mul_one]
    · intro b' _ hb'
      rw [← Matrix.mul_sum, ← SymPlGH.Paper.StepsNumbering.numKron_sum]
      have hz : ∑ a, passageBlock (L.listWirePass iw) b' a * passageBlock (L.listWirePass iw) b a = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [pm.columnProduct a b' b, if_neg hb']
      rw [hz, Matrix.kronecker_zero, Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  calc L.Pnᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ W.rimg iw j b) * L.Pn
      = L.Pnᴴ * ∑ a, L.Pn * (W.rimg iw j a ⊗ₖ passageBlock (L.listWirePass iw) b a) := by
        rw [key, Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Matrix.mul_assoc, hiso, Matrix.one_mul]

section Strings

open SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted SymPlGH.Paper.StepsFamilyNumbering

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **A letter of a string as a carrier of the fine code family**: the fine strand of its side, or its dual. -/
def fineLetterCarrier (l : FineLetter) : d.codeFamily.Carrier (fineWire d l.1) :=
  if l.2 then SymPlGH.Paper.StepsDualCarrier.dualCarrier (d.strandCarrier l.1) else d.strandCarrier l.1

/-- **The passages of a letter carrier are the passages of the label wires through the letter.** -/
theorem fineLetterCarrier_pass (l : FineLetter) (b : Bool) :
    (fineLetterCarrier d l).pass b = labelCross d l b := by
  unfold fineLetterCarrier labelCross
  by_cases h : l.2
  · rw [if_pos h, if_pos h]
    ext ⟨z, y⟩ ⟨x, z'⟩
    change SymPlGH.Paper.StepsDualYB.mate (d.pass b l.1) (z, y) (x, z') = labelPassDual (d.pass b l.1) (z, y) (x, z')
    have e := congrFun (congrFun (SymPlGH.Paper.StepsDualYB.passageBlock_mate (d.pass b l.1) y x) z) z'
    simp only [passageBlock, Matrix.map_apply] at e
    rw [e]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

/-- **The numbered label of the side `b` at the place `k`** of a string, with the number `j` at its leg. -/
def numRead (L : List FineLetter) (kk : ℕ) (b : Bool) (j : Fin (d.codeFamily.slotCount sort b)) :
    Matrix (Fin k × stringWire d L) (Fin k × stringWire d L) ℂ :=
  ∑ x, (famWires R full).rimg b j x ⊗ₖ placeRead d L kk b x

/-- **The numbered label of a later letter is carried across the first letter.** -/
theorem numRead_succ (l : FineLetter) (L : List FineLetter) (kk : ℕ) (b : Bool)
    (j : Fin (d.codeFamily.slotCount sort b)) (k₁ k₂ : Fin k) (z z' : fineWire d l.1)
    (u u' : stringWire d L) :
    numRead d R full (l :: L) (kk + 1) b j (k₁, (z, u)) (k₂, (z', u')) =
      ∑ y, ((famPass R full (fineLetterCarrier d l)).Pnᴴ *
          ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ (famWires R full).rimg b j y) *
          (famPass R full (fineLetterCarrier d l)).Pn) (k₁, z) (k₂, z') * placeRead d L kk b y u u' := by
  have pm : CheckerboardBlockProjections ((famPass R full (fineLetterCarrier d l)).listWirePass b) :=
    ((fineLetterCarrier d l).magic b)
  have hc := fun y => conj_rimg (famPass R full (fineLetterCarrier d l)) rfl b pm j y
  simp only [hc]
  have hp : (famPass R full (fineLetterCarrier d l)).listWirePass b = labelCross d l b := by
    change (fineLetterCarrier d l).pass b = _
    exact fineLetterCarrier_pass d l b
  rw [hp]
  have herm : ∀ y x, (passageBlock (labelCross d l b) y x)ᴴ = passageBlock (labelCross d l b) y x := by
    intro y x
    have := (pm.hermitian y x).eq
    rw [hp] at this
    exact this
  have inner : ∀ x, placeRead d (l :: L) (kk + 1) b x (z, u) (z', u') =
      ∑ y, passageBlock (labelCross d l b) y x z z' * placeRead d L kk b y u u' := by
    intro x
    show (∑ y, (passageBlock (labelCross d l b) y x)ᴴ ⊗ₖ placeRead d L kk b y) (z, u) (z', u') = _
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.kroneckerMap_apply, herm]
  unfold numRead
  rw [Matrix.sum_apply]
  calc ∑ x, ((famWires R full).rimg b j x ⊗ₖ placeRead d (l :: L) (kk + 1) b x) (k₁, (z, u)) (k₂, (z', u'))
      = ∑ x, (famWires R full).rimg b j x k₁ k₂ *
          ∑ y, passageBlock (labelCross d l b) y x z z' * placeRead d L kk b y u u' :=
        Finset.sum_congr rfl fun x _ => by rw [Matrix.kroneckerMap_apply]; erw [inner x]
    _ = ∑ y, (∑ x, (famWires R full).rimg b j x k₁ k₂ * passageBlock (labelCross d l b) y x z z') *
          placeRead d L kk b y u u' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [Matrix.sum_apply]
        exact Finset.sum_congr rfl fun x _ => by rw [Matrix.kroneckerMap_apply]; rfl

end Strings

end SymPlGH.Paper.Section15Steps
