module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreWitnessNorm
public import SymPlGH.Evaluation.Odd.Codes.FrobCharCuts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The cuts of the characters of the centre at the cell are sums of pin cuts (Lemma 15.17)

Lemma 15.17 (the turned action of a copy of the centre is the multiplication by its
block unit), Section 15 (the second fused letter read along the unitary of the grade of `l(R, 1)`).

* `cellHeadPin`: the head pin blocks at the cell, `P_(t₀ p)` on the first fused letter and `Ūᴴ P_(t₀ p) Ū` on the
  second, `Ū` the unitary of the grade of `l(R, 1)`; they are self-adjoint orthogonal idempotents summing to `1`
  (`cellHeadPin_herm`, `cellHeadPin_orth`, `sum_cellHeadPin`);
* `cellPosCut_eq_headPin`: the position cut of a pin is its head pin block beside `1`;
* `cellCentreCut_idem`, `cellCentreCut_herm`: the cuts of the characters of the head pin blocks beside `1` are
  self-adjoint idempotents, for any characters (the premises `hZFF`, `hZFh` of the frame counts).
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

/-- **The head pin blocks at the cell**: `P_(t₀ p)` on the first fused letter, `Ūᴴ P_(t₀ p) Ū` on the second. -/
def cellHeadPin (a : Fin 2) (p : oneSlotPt S) : Matrix (Fin q) (Fin q) ℂ :=
  if a = 0 then cellWvPinBlock Y (cellPairPt S) p else (RHS)ᴴ * cellWvPinBlock Y (cellPairPt S) p * (RHS)

/-- The head pins of the cell are self-adjoint. -/
theorem cellHeadPin_herm (a : Fin 2) (p : oneSlotPt S) : (cellHeadPin Y a p)ᴴ = cellHeadPin Y a p := by
  unfold cellHeadPin
  split_ifs
  · exact cellWvPinBlock_conjTranspose Y (cellPairPt S) p
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      cellWvPinBlock_conjTranspose Y (cellPairPt S) p, Matrix.mul_assoc]

set_option maxHeartbeats 1600000 in
/-- The head pins of the cell are orthogonal idempotents. -/
theorem cellHeadPin_orth (a : Fin 2) (p p' : oneSlotPt S) :
    cellHeadPin Y a p * cellHeadPin Y a p' = if p = p' then cellHeadPin Y a p else 0 := by
  have hU := srcMat_unitary Y.M (Charged.keptGradeOf period (Charged.chargeOf period
    (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))
  have e : (RHS)ᴴ * cellWvPinBlock Y (cellPairPt S) p * (RHS) * ((RHS)ᴴ * cellWvPinBlock Y (cellPairPt S) p' * (RHS))
      = (RHS)ᴴ * (cellWvPinBlock Y (cellPairPt S) p * cellWvPinBlock Y (cellPairPt S) p') * (RHS) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (RHS), hU, Matrix.one_mul]
  unfold cellHeadPin
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    rw [cellWvPinBlock_row Y _ p p']
    by_cases hp : p = p'
    · subst hp
      simp only [↓reduceIte]
    · simp only [hp, ↓reduceIte]
  · simp only [ha, ↓reduceIte]
    rw [e, cellWvPinBlock_row Y _ p p']
    by_cases hp : p = p'
    · subst hp
      simp only [↓reduceIte]
    · simp only [hp, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

/-- The head pins of the cell sum to the identity. -/
theorem sum_cellHeadPin (a : Fin 2) : ∑ p, cellHeadPin Y a p = 1 := by
  have hI := srcMat_iso Y.M (Charged.keptGradeOf period (Charged.chargeOf period
    (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))
  unfold cellHeadPin
  split_ifs
  · exact sum_cellWvPinBlock_row Y
  · rw [← Finset.sum_mul, ← Finset.mul_sum, sum_cellWvPinBlock_row Y, Matrix.mul_one, hI]

set_option maxHeartbeats 800000 in
/-- **The position cut of a pin is its head pin block beside `1`.** -/
theorem cellPosCut_eq_headPin (p : oneSlotPt S) (a : Fin 2) :
    cellPosCut Y p a = cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  have hI := srcMat_iso Y.M (Charged.keptGradeOf period (Charged.chargeOf period
    (Charged.dletter period true Degree.negOne)) (Charged.isKeptD_negOne period true))
  unfold cellPosCut cellHeadPin
  split_ifs
  · rfl
  · show ((RHS) ⊗ₖ ((RVS) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ * (cellWvPinBlock Y (cellPairPt S) p ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * ((RHS) ⊗ₖ ((RVS) ⊗ₖ (1 : Matrix Unit Unit ℂ))) = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, hI, Matrix.one_kronecker_one]

/-- **The cuts of the characters of the head pin blocks are idempotent** (the premise `hZFF`). -/
theorem cellCentreCut_idem {H : Type} [Fintype H] (χ : Fin 2 → oneSlotPt S → H → ℂ) (a : Fin 2)
    (v : PinChar (n := fun _ => Fin q × (Fin q × Unit))
      (fun a p => cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) χ) :
    charCut (fun a p => cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) χ a v *
        charCut (fun a p => cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) χ a v =
      charCut (fun a p => cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) χ a v := by
  have hQo : ∀ a t t', (cellHeadPin Y a t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
      (cellHeadPin Y a t' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) =
      if t = t' then cellHeadPin Y a t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) else 0 := fun a t t' => by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, cellHeadPin_orth Y a t t']
    by_cases ht : t = t'
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ht)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false ht),
        Matrix.zero_kronecker]
  rw [charCut_mul hQo a v v, ite_eq_left_of_eq_true _ _ (eq_self _)]

/-- **The cuts of the characters of the head pin blocks are self-adjoint** (the premise `hZFh`). -/
theorem cellCentreCut_herm {H : Type} [Fintype H] (χ : Fin 2 → oneSlotPt S → H → ℂ) (a : Fin 2)
    (v : PinChar (n := fun _ => Fin q × (Fin q × Unit))
      (fun a p => cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) χ) :
    (charCut (fun a p => cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) χ a v)ᴴ =
      charCut (fun a p => cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) χ a v :=
  charCut_conjTranspose (fun a t => by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, cellHeadPin_herm Y a t]) a v

end RNatCell

end SymPlGH.Evaluation.Odd.Record
