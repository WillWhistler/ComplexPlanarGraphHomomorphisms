module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCutLeaves
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWvPinBlockTrace

/-!
# The head pin blocks at the copied point pair have the trace `|S| |T| / q` (Section 15)

See Section 15.

The head pin block of either fused letter at a pin has the trace `|S| |T| / q`: on the first letter it is the junction
block of the pins through `Wᵛ` (`cellWvPinBlock_trace`), on the second its conjugate by the unitary of the grade of
`l(R, 1)` (`cellHeadPin_trace`). So it is a nonzero orthogonal projection, and so is the head beside `1`
(`cellHeadPin_ne_zero`, `cellHeadPin_kron_ne_zero`, `cellHeadPin_kron_herm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- **The head pin block of either fused letter has the trace `|S| |T| / q`** (for Lemma 15.17). -/
theorem cellHeadPin_trace (a : Fin 2) (p : oneSlotPt S) :
    (cellHeadPin Y a p).trace = (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  have hU := srcMat_unitary Y.M (Charged.keptGradeOf period (Charged.chargeOf period
    (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))
  unfold cellHeadPin
  split_ifs
  · exact cellWvPinBlock_trace Y p
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    exact cellWvPinBlock_trace Y p

/-- **The head pin block is not zero.** -/
theorem cellHeadPin_ne_zero (a : Fin 2) (p : oneSlotPt S) : cellHeadPin Y a p ≠ 0 := by
  intro h
  have e := cellHeadPin_trace Y a p
  rw [h, Matrix.trace_zero] at e
  obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
  obtain ⟨y⟩ := (inferInstance : Nonempty pair.leftSupport)
  have hS : (pair.rightSupport.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x.1, x.2⟩)
  have hT : (pair.leftSupport.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨y.1, y.2⟩)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos x.1).ne'
  exact mul_ne_zero (mul_ne_zero hS hT) (inv_ne_zero hq) e.symm

/-- **The head beside `1` is not zero.** -/
theorem cellHeadPin_kron_ne_zero (a : Fin 2) (p : oneSlotPt S) :
    cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) ≠ 0 := by
  intro h
  refine cellHeadPin_ne_zero Y a p ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
  ext i j
  have e := congrFun (congrFun h (i, (x.1, ()))) (j, (x.1, ()))
  simpa [Matrix.kroneckerMap_apply] using e

/-- **The head beside `1` is self-adjoint.** -/
theorem cellHeadPin_kron_herm (a : Fin 2) (p : oneSlotPt S) :
    (cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))ᴴ =
      cellHeadPin Y a p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, cellHeadPin_herm, Matrix.conjTranspose_one]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
