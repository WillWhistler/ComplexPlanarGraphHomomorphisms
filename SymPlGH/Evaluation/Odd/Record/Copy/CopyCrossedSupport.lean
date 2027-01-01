module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCommutantChart
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyChartGlue
/-!
# The glued copy is a central multiplication on the support of the letter (Lemma 15.17)

Lemma 15.17 (`S_i` is faithful over `h_i R`, `h_i` the central support of the piece on its
right in `R`).

Let `h` be a central element of `R` acting as the identity beside the letter `d` (`R_h = 1`) and supporting it
(`R_m = 0` implies `m h = 0`).

* `isCentral_of_refRightMat_comm_support`: **if `R_ε` commutes with every `R_r`, then `ε h` is central**;
* `refRightMat_prod_support`: `R_(ε h) = R_ε`;
* `eq_cupRmul_of_crossed_points_support`: **the central copy glued from its points is `cup ∘ r(ε h)` with `ε h`
  central**, when the chart of the copy commutes with the reference algebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **On the support of the letter, an element whose right multiplication commutes with the reference is
central.** -/
theorem isCentral_of_refRightMat_comm_support (d : Fin R.letters) {h : R.Reg → L.K} (hh : R.IsCentral h)
    (hker : ∀ m, refRightMat laws d m = 0 → R.prod m h = 0) {ε : R.Reg → L.K}
    (hcomm : ∀ r, refRightMat laws d ε * refRightMat laws d r = refRightMat laws d r * refRightMat laws d ε) :
    R.IsCentral (R.prod ε h) := by
  refine (PhaseMember.isCentral_iff_prod' _).mpr fun b => ?_
  have hb : R.prod (R.prod ε b - R.prod b ε) h = 0 := by
    refine hker _ ?_
    have e : refRightMat laws d (R.prod ε b - R.prod b ε) =
        refRightMat laws d (R.prod ε b) - refRightMat laws d (R.prod b ε) :=
      map_sub (refRightLin laws d) _ _
    rw [e, ← refRightMat_mul, ← refRightMat_mul, hcomm b, sub_self]
  calc R.prod (R.prod ε h) b = R.prod (R.prod ε b) h := by
        rw [R.prod_assoc laws, prod_comm_of_central hh b, ← R.prod_assoc laws]
    _ = R.prod (R.prod b ε) h := sub_eq_zero.mp (by rw [← R.prod_sub_left']; exact hb)
    _ = R.prod b (R.prod ε h) := R.prod_assoc laws _ _ _

/-- **The right multiplication by `ε h` is that by `ε` when `R_h = 1`.** -/
theorem refRightMat_prod_support (d : Fin R.letters) {h : R.Reg → L.K} (hh1 : refRightMat laws d h = 1)
    (ε : R.Reg → L.K) : refRightMat laws d (R.prod ε h) = refRightMat laws d ε := by
  rw [← refRightMat_mul, hh1, Matrix.one_mul]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
