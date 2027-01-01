module

public import SymPlGH.Paper.RealHadamard.Failures

/-!
# The pins of the cubic example are not cofacial

The pins of the cubic example lie on two faces (`cubic_pins_on_two_faces`), but on
no single face: with pins on one face the quartic phase would have vanishing third
differences on the solutions (`cubeSum_quarticPhase_eq_zero`), while on the
solutions of the cubic example its third difference in the directions of `s₁`, `t₂`
and `y_{u1}` is `1` (Section 49).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement

/-- The proper shore assignment of the cubic example: `z₁, z₂, z₃` and the leaves at
`u`, `v` on the left. -/
def cubicSide (w : Fin 13) : Bool := decide (5 ≤ w.val)

/-- The direction of a parameter: the labels `x` at `z₁, z₃` (`i = 0`), at `z₂, z₃`
(`i = 1`) or `y` at `u, v` (`i = 2`) change. -/
def cubicDirection (i : Fin 3) (w : Fin 13) : ZMod 2 × ZMod 2 :=
  if i = 0 then (if w = 0 ∨ w = 2 then (1, 0) else 0)
  else if i = 1 then (if w = 1 ∨ w = 2 then (0, 1) else 0)
  else (if w = 5 ∨ w = 6 then (1, 0) else 0)

/-- **The pins of the cubic example do not lie on one face.** -/
theorem cubic_pins_not_cofacial : ¬ (apexGraph cubicGraph cubicPinSet).IsPlane := by
  intro hplane
  have h := cubeSum_quarticPhase_eq_zero hplane (side := cubicSide) (by decide)
    (cubicLabelling 0 0 0) (by decide) cubicDirection (by decide) (by decide)
  revert h
  decide

end SymPlGH.Paper.RealHadamard
