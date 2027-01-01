module

public import SymPlGH.Complexity.Structured.UnaryMultiplication

/-!
# Fixed powers of an input-paid unary dimension

The exponent is fixed when the program is constructed. Every
intermediate product is a physically represented unary word, so the
standard-TM2 composition has a polynomial bound for each fixed power.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev FixedUnaryPower.U := unaryNatBitEncoding
open FixedUnaryPower

/-- The polynomial-time program sending `value` to `value ^ degree`. -/
noncomputable def fixedUnaryPower : (degree : ℕ) →
    Program ℕ ℕ U U
  | 0 => constant U U 1
  | degree + 1 =>
      mulUnary.comp
        ((Program.identity U).fanout
          (fixedUnaryPower degree))

/-- The program for a fixed degree `d` sends `n` to `n ^ d`. -/
@[simp] theorem fixedUnaryPower_run
    (degree value : ℕ) :
    (fixedUnaryPower degree).run value =
      value ^ degree := by
  induction degree with
  | zero => simp [fixedUnaryPower]
  | succ degree ih =>
      simp [fixedUnaryPower, ih, pow_succ]
      ac_rfl

end SymPlGH.Complexity.Structured
