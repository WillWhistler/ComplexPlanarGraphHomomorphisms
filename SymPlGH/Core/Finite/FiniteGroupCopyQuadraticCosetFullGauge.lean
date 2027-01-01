module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseShift
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure

/-!
# Full-support quadratic gauges on coset fields

A full-support quadratic phase may be raised to a degree and
multiplied into a coset-quadratic field. The support coset stays the
same; the new scalar is the old scalar times the gauge at the shift,
and the new normalized phase is the shifted gauge times the old phase.
This is the source-level vertex-degree step.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]

/-- Raising a unit quadratic phase to an arbitrary natural degree
preserves its quadratic law. -/
theorem GroupCopyQuadraticPhase.pow
    {L : AddSubgroup A} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (degree : ℕ) :
    GroupCopyQuadraticPhase L
      (fun x => phase x ^ degree) := by
  induction degree with
  | zero =>
      simpa using (groupCopyQuadraticPhase_one (L := L))
  | succ degree ih =>
      simpa [pow_succ] using ih.mul hphase

end SymPlGH.Core
