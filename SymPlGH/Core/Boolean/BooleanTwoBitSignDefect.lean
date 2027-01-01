module

public import SymPlGH.Core.Boolean.BooleanQuadraticRefinement
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Two free bits in the signed defect readout

The table is indexed in order `00,10,01,11`. Equal sums of the four
exponent bits give equal quadratic cross coefficients. Toggling the
last bit is the single sign defect at the all-ones point.
-/

@[expose] public section

namespace SymPlGH.Core

/-- The complete sign sum on two bits with one linear twist. -/
def booleanTwoBitSignReadout (q00 q10 q01 q11 w0 w1 : ZMod 2) : ℤ :=
  booleanSign q00 + booleanSign (q10 + w0) + booleanSign (q01 + w1) +
    booleanSign (q11 + w0 + w1)

/-- Two quadratic sign tables with equal cross coefficient have an
exact two-bit distinguishing readout after toggling the top entry of
one of the tables. Both readout coefficients are nonzero. -/
theorem booleanTwoBitSignDefect_readouts :
    ∀ a00 a10 a01 a11 b00 b10 b01 b11 : ZMod 2,
      a00 + a10 + a01 + a11 = b00 + b10 + b01 + b11 →
      ∃ w0 w1 : ZMod 2,
        let first := booleanTwoBitSignReadout a00 a10 a01 a11 w0 w1
        let second := booleanTwoBitSignReadout b00 b10 b01 (b11 + 1) w0 w1
        first ≠ 0 ∧ second ≠ 0 ∧ |first| ≠ |second| := by
  decide

end SymPlGH.Core
