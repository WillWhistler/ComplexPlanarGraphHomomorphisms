module

public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.DatumExpect

/-!
# Successive cuts of an opened map

Lemma 15.17 (available projections and the component `e` act on the reference
by left multiplication; `e ≤ h` means `e h = e`).

Cutting by `z'` and then by `z` is cutting by the product `z z'` (`ocut_ocut`); cutting by the unit
does nothing (`ocut_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
include laws

/-- **Successive cuts are the cut by the product.** -/
theorem ocut_ocut {u v : List (Fin R.letters)} (z z' : R.Reg → L.K) (f : R.OMap u v) :
    ocut R z (ocut R z' f) = ocut R (R.prod z z') f := by
  ext p q
  simp only [ocut, Matrix.of_apply, Finset.mul_sum]
  rw [← leftMul_mul_leftMul laws]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The cut by the unit is the identity.** -/
theorem ocut_unit {u v : List (Fin R.letters)} (f : R.OMap u v) : ocut R R.unit f = f := by
  ext p q
  simp only [ocut, Matrix.of_apply, leftMul_unit laws, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
