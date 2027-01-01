module

public import SymPlGH.Problem.Matching.MatchingRawCodeSkewMatrixCorrect
public import SymPlGH.Problem.Matching.MatchingRawCodeOrientationProgram

/-!
# RawCode skew producer at the odd-face solver's orientation

The Boolean toggle list returned by the standard face-incidence solver
is interpreted through `ZMod 2` in the planar Pfaffian certificate.
Its final Boolean edge reversal is the same physical list bit used by
the matrix producer, including default `false` beyond the list end.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian

/-- The flip bit of a right edge read from the toggles is the toggle at that edge's index, `false`
    when missing. -/
theorem zmod2FlipBool_matchingFlipOfBits
    (code : RawCode)
    (toggles : List Bool)
    (edge : Fin code.right.length) :
    zmod2FlipBool (matchingFlipOfBits code toggles edge) =
      toggles[edge.val]?.getD false := by
  cases hbit : toggles[edge.val]?.getD false <;>
    simp [matchingFlipOfBits, boolParityValue,
      zmod2FlipBool, hbit, ZMod.val_one]

end SymPlGH.Problem.Matching
