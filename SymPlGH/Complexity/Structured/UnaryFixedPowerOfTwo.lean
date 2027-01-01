module

public import SymPlGH.Complexity.Structured.UnaryMultiplication

/-!
# Fixed powers of two on unary dimensions

Repeated source-paid unary doubling multiplies a dimension by a fixed
power of two. The program remains a standard TM2 program for every
fixed number of doublings, without embedding a long unary constant.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev UnaryFixedPowerOfTwo.U := unaryNatBitEncoding
open UnaryFixedPowerOfTwo

/-- Double one input-paid unary dimension. -/
noncomputable def doubleUnary : Program ℕ ℕ U U := by
  let identity := Program.identity U
  exact addUnary.comp (identity.fanout identity)

/-- The unary program doubles its input. -/
@[simp] theorem doubleUnary_run (value : ℕ) :
    doubleUnary.run value = 2 * value := by
  simp [doubleUnary]
  omega

/-- Multiply a unary dimension by `2^steps` using a fixed composition
of source-paid doubling machines. -/
noncomputable def fixedPowerOfTwoUnary :
    (steps : ℕ) → Program ℕ ℕ U U
  | 0 => Program.identity U
  | steps + 1 => doubleUnary.comp (fixedPowerOfTwoUnary steps)

/-- The unary program multiplies its input by `2 ^ steps`. -/
@[simp] theorem fixedPowerOfTwoUnary_run
    (steps value : ℕ) :
    (fixedPowerOfTwoUnary steps).run value =
      2 ^ steps * value := by
  induction steps with
  | zero => simp [fixedPowerOfTwoUnary]
  | succ steps ih =>
      simp only [fixedPowerOfTwoUnary,
        Program.comp_run, doubleUnary_run, ih,
        pow_succ]
      ring

end SymPlGH.Complexity.Structured
