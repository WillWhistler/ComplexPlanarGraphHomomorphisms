module

public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# A map with zero Gram is zero

By trace positivity (`eq_zero_of_trace_adj_mul_self`), a left-linear opened map whose Gram `f^* f` has zero trace at
the unit is zero (`eq_zero_of_trace_oadj_ocomp`); in particular a left-linear map with zero Gram is zero
(`eq_zero_of_oadj_ocomp_eq_zero`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A map whose Gram has zero trace is zero** (trace positivity). -/
theorem eq_zero_of_trace_oadj_ocomp {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f)
    (h : Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws f) f)) = 0) : f = 0 := by
  have e : atUnit (R.regAlgebra laws) (ocomp laws (oadj laws f) f) =
      R.adj (atUnit (R.regAlgebra laws) f) * atUnit (R.regAlgebra laws) f := by
    unfold ocomp
    rw [atUnit_compNode, atUnit_oadj]
  rw [e] at h
  rw [R.eq_leftExtend_atUnit laws hf, eq_zero_of_trace_adj_mul_self laws _ h, leftExtend_zero laws]

/-- **A map with zero Gram is zero** (trace positivity). -/
theorem eq_zero_of_oadj_ocomp_eq_zero {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f)
    (h : ocomp laws (oadj laws f) f = 0) : f = 0 :=
  eq_zero_of_trace_oadj_ocomp (laws := laws) hf (by rw [h]; simp [atUnit, Matrix.trace])

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
