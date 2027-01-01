module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRightMul
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.Row.RowLineBank
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth

@[expose] public section

attribute [local simp] Function.swap

/-!
# Right multiplications of the empty word and their adjoints (Lemma 15.17)

Lemma 15.17 (the copies of the centre at the places of its sort).

* `RecordDatum.oadj_rmulO`: the adjoint of a right multiplication is the right multiplication by the star.
* `RecordDatum.rmulO_unit`: the right multiplication by the unit is the identity of the empty word.
* `RecordDatum.sum_rmulO_oadj`: the completeness of the right multiplications by a family of elements over its places,
  `Σ_x R_{γ_x(h)} R_{γ_x(k)}^* = δ_{hk}`, from `Σ_x γ_x(k)^* γ_x(h) = δ_{hk} 1`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The adjoint of a right multiplication of the empty word is the right multiplication by the star.** -/
theorem oadj_rmulO (k : R.Reg → L.K) : oadj laws (rmulO laws k) = rmulO laws (R.star k) := by
  unfold oadj
  rw [atUnit_rmulO, R.adj_kronecker, R.adj_one, ← rightMulR_eq (laws := laws), adj_rightMul_star (laws := laws),
    rightMulR_eq (laws := laws)]
  rfl

/-- **The right multiplication by the unit is the identity of the empty word.** -/
theorem rmulO_unit : rmulO laws R.unit = oid laws [] := by
  have h : R.rightMul R.unit = (1 : L.K) • 1 := by
    rw [one_smul]
    ext i a
    simp only [rightMul, Matrix.of_apply, Matrix.one_apply]
    rw [← laws.mul_unit i a]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [rmulO_eq_smul_oid (laws := laws) h, one_smul]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
