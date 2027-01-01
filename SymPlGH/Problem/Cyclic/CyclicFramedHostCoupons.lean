module

public import SymPlGH.Problem.Cyclic.CyclicFramedCheckerboard
public import SymPlGH.Problem.Native.NativeGradedMatrixHost
public import SymPlGH.Problem.BlackFace.BlackFaceHostPatchValue
public import Mathlib.LinearAlgebra.Matrix.Trace
/-!
# Fixed charged host coupons in a framed cyclic presentation

Use the placed signed left path at grade one. Its edge period and
Hadamard normalization determine the exact equality scalar. The
row-column product and trace preserve the required opposite grades.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH SymPlGH.Diagram SymPlGH.Record SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "one[" a "]" => (fun _ : Fin 1 => a)

theorem leftDivides_local : (localPalette D entry).leftOrder ∣ C.tagPeriod :=
  (Nat.gcd_dvd_left D.leftFramedOrder entry).trans C.leftDivides

theorem rightDivides_local : (localPalette D entry).rightOrder ∣ C.tagPeriod :=
  (Nat.gcd_dvd_left D.rightFramedOrder entry).trans C.rightDivides

/-- The original marked palette gives the one-current through-wire. -/
def hostThrough : MarkedRectangularOperator Local one[false] one[false] one[1] one[1] :=
  signedLeftPath Local C.tagPeriod C.tag_period_positive C.rightDivides_local C.leftDivides_local

/-- Its exact coefficient in the unscaled local presentation. -/
theorem hostThrough_table (positive : 0 < q) (i j : Fin q) :
    C.hostThrough.table one[Sum.inl i] one[Sum.inl j] = if i = j then (q : D.presentation.field.K)^2 else 0 := by
  have block (x y : Fin q) : D.presentation.block x y = (1 : D.presentation.field.K) * (RingHom.id _) (D.presentation.block x y) :=
    (one_mul _).symm
  have connector : ∀ x y, parallelPathConnector D.presentation.block C.tagPeriod x y =
      scaledEqualityConnector (q : D.presentation.field.K) x y := by
    simpa only [one_pow,mul_one] using cyclicParallelPath_eq_scaledEquality C.tagPeriod C.tag_period_positive
      (RingHom.id _) (1 : D.presentation.field.K) block C.tagPeriod_block_pow (C.local_isHadamard positive)
  change (signedLeftPath Local C.tagPeriod C.tag_period_positive C.rightDivides_local C.leftDivides_local).table
    one[Sum.inl i] one[Sum.inl j] = _
  rw [signedLeftPath_table Local C.tagPeriod C.tag_period_positive C.rightDivides_local C.leftDivides_local
    (q : D.presentation.field.K) connector]
  by_cases same : i = j
  · simp [same,shoreSide,pow_two]
  · simp [same]

private def leftColour (q : ℕ) : Fin q ↪ (Fin q ⊕ Fin q) := ⟨Sum.inl,Sum.inl_injective⟩

variable {d : ℕ} (basis : Domain d ≃ Fin q × Fin q)

end SymPlGH.TwoSorted.FramedCyclicPresentation
