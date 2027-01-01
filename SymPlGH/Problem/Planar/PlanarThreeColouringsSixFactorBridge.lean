module

public import SymPlGH.Problem.Planar.PlanarPottsProgramRecoveryAdapter
public import SymPlGH.Problem.Counting.CountingOneInThreeHardness
public import SymPlGH.Problem.Planar.PlanarPottsColourFactorRecovery

/-!
# The precise six-frame obligation for the planar colouring anchor

The geometric construction may give six colourings per satisfying
positive one-in-three assignment, one for each global permutation of
the three colours. A costed compiler to certified planar maps and that
one exact count equation suffice for the completeness
adapter. Division by six is an actual standard-bit polynomial-time
recovery program, including on zero answers.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev PlanarThreeColouringsSixFactorBridge.N := natBitEncoding
open PlanarThreeColouringsSixFactorBridge
noncomputable abbrev PlanarThreeColouringsSixFactorBridge.S :=
  PositiveOneInThreeHardness.targetEncoding
private noncomputable abbrev P := pottsInputBitEncoding

/-- Recover the positive one-in-three answer from the single planar
three-colouring answer by exact division by six. -/
noncomputable def positiveOneInThreeSixRecoverProgram :
    Program (PositiveOneInThreeCNF × ℕ) ℕ
      (prodBitEncoding S N) N := by
  let Input := prodBitEncoding S N
  let answer : Program _ _ Input N := projectSecond S N
  let markers : Program _ _ Input (listBitEncoding N) :=
    constant Input (listBitEncoding N) []
  exact PlanarPottsColourFactorRecovery.recover.comp
    (markers.fanout answer)

/-- The recovery program divides the answer by 6. -/
@[simp] theorem positiveOneInThreeSixRecoverProgram_run
    (formula : PositiveOneInThreeCNF) (answer : ℕ) :
    positiveOneInThreeSixRecoverProgram.run
      (formula, answer) = answer / 6 := by
  simp [positiveOneInThreeSixRecoverProgram,
    PlanarPottsColourFactorRecovery.recover_run]

end SymPlGH.Problem
