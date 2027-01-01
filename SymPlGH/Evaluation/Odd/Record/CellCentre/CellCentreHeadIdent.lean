module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCutLeaves
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The head pin blocks of the cell are the heads of the relative units (Section 15)

Section 15 (`W := F(V)`, identified with `F(V_(R,-1))` through the opening of the source),
Lemma 15.17.

* `pairPassage_V_block`: the pair passage through a right carrier is the one through the left carrier of the same
  grade read along the unitary of the grade (`srcMat_hom`, `srcMat_iso`);
* `cellHeadPin_zero`, `cellHeadPin_one`: the head pin blocks are the blocks at the copied point pair of the pair
  passages through the first letters `W_(N−1)` and `V_(N−1)` of the two fused letters, the heads `F_t` of the
  relative units of the comparison codes;
* `charCut_eq_sum_relCols`: **the cut of a character is the action of the sum of the relative-unit columns over its
  pins** when every head pin block beside `1` is the action of its column (the premise `hZF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.WLY Notation.eBY Notation.cSY Notation.padInclY
  Notation.ExtLetters Notation.UReal Notation.inclTF Notation.probeLetters Notation.XW Notation.RHS_RVS

/-- The kept grade of the right head letter is the last kept grade. -/
theorem keptGrade_rightHead :
    Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
      (Charged.isKeptD_one period true) = Charged.KeptGrade.last period := by
  apply Subtype.ext
  show (Charged.keptGradeOf period _ _).1 = period - 1
  unfold Charged.keptGradeOf
  simp only [Charged.chargeOf_dletter, Charged.letterEquiv_letter, ite_true]
  show ((-(Degree.one : Degree period).charge : ZMod period)).val = period - 1
  rw [Degree.charge_one]
  exact Charged.negOne_val period

include Y in
/-- **The pair passage through a right carrier is the one through the left carrier read along the unitary of the
grade** (for Lemma 15.17): `B^V(t, t') = Uᴴ B^W(t, t') U`. -/
theorem pairPassage_V_block (m : Charged.KeptGrade period) (t t' : oneSlotPt S) :
    passageBlock (pairPassage (S.V m.1)) t t' =
      (srcMat D m)ᴴ * passageBlock (pairPassage (S.W m.1)) t t' * srcMat D m := by
  have hH := srcMat_hom Y.M m
  have hI := srcMat_iso Y.M m
  have hU := srcMat_unitary Y.M m
  have hb : ∀ s a b, passageBlock ((S.V m.1).pass s) a b =
      (srcMat D m)ᴴ * passageBlock ((S.W m.1).pass s) a b * srcMat D m := fun s a b => by
    rw [Matrix.mul_assoc, hH s a b, ← Matrix.mul_assoc, hI, Matrix.one_mul]
  obtain ⟨t₁, t₂⟩ := t
  obtain ⟨t₁', t₂'⟩ := t'
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, hb false, hb true]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (srcMat D m), hU, Matrix.one_mul]

/-- **The head pin block of the first fused letter is the block of the pair passage through `W_(N−1)`.** -/
theorem cellHeadPin_zero (t : oneSlotPt S) :
    cellHeadPin Y 0 t =
      passageBlock (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period ShoreCharged.Vd)))
        (cellPairPt S) t := by
  have e0 : cellHeadPin Y 0 t = cellWvPinBlock Y (cellPairPt S) t :=
    ite_eq_left_of_eq_true _ _ (eq_self _)
  rw [e0]
  ext i j
  have h := congrFun (congrFun (cellPairPassMat_letter Y true) ((cellWireLetterEquiv Y true).symm i, cellPairPt S))
    (t, (cellWireLetterEquiv Y true).symm j)
  simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply] at h
  exact h

set_option maxHeartbeats 800000 in
/-- **The head pin block of the second fused letter is the block of the pair passage through `V_(N−1)`.** -/
theorem cellHeadPin_one (t : oneSlotPt S) :
    cellHeadPin Y 1 t = passageBlock (pairPassage (S.V (Charged.KeptGrade.last period).1)) (cellPairPt S) t := by
  have e1 : cellHeadPin Y 1 t = (RHS)ᴴ * cellWvPinBlock Y (cellPairPt S) t * (RHS) :=
    ite_eq_right_of_eq_false _ _ (eq_false (by decide))
  have eW : cellWvPinBlock Y (cellPairPt S) t =
      passageBlock (pairPassage (S.W (Charged.KeptGrade.last period).1)) (cellPairPt S) t := by
    ext i j
    have h := congrFun (congrFun (cellPairPassMat_letter_true Y)
      ((cellWireLetterEquiv Y true).symm i, cellPairPt S)) (t, (cellWireLetterEquiv Y true).symm j)
    simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply] at h
    exact h
  rw [e1, eW, pairPassage_V_block Y (Charged.KeptGrade.last period), keptGrade_rightHead]

/-- **The cut of a character is the action of the sum of the relative-unit columns over its pins**: if every head pin block beside `1` is `Σ_x e_t(x) Q_x`, then so is every cut, with the columns summed over its
pins. -/
theorem charCut_eq_sum_relCols {H X : Type} [Fintype H] [Fintype X] (χ : Fin 2 → oneSlotPt S → H → ℂ) (a : Fin 2)
    (e : oneSlotPt S → X → ℂ) (QJ : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hF : ∀ t, cellHeadPin Y a t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) = ∑ x, e t x • QJ x)
    (v : PinChar (n := fun _ => Fin q × (Fin q × Unit))
      (fun a p => cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) χ) :
    charCut (fun a p => cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) χ a v =
      ∑ x, (∑ t ∈ Finset.univ.filter (fun t => cellHeadPin Y a t ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) ≠ 0 ∧ χ a t = v.1), e t x) • QJ x := by
  unfold charCut
  rw [Finset.sum_congr rfl fun t _ => hF t, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_smul.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
