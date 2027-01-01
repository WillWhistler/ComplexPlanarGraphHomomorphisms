module

public import SymPlGH.Problem.Planar.PlanarPottsProgramRecoveryAdapter
public import SymPlGH.Problem.Counting.CountingOneInThreeHardness
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# Source-computable normalization for planar three-colouring hardness

A planarizer need only preserve the source count up to a positive factor
computed from the source instance. The checked recovery program divides
the oracle answer by that factor. In particular, a crossover with a
constant local multiplicity can be used once its number of occurrences
is computed by a costed source program.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev PlanarThreeColouringsVariableFactorBridge.N := natBitEncoding
open PlanarThreeColouringsVariableFactorBridge
noncomputable abbrev PlanarThreeColouringsVariableFactorBridge.S :=
  PositiveOneInThreeHardness.targetEncoding
noncomputable abbrev PlanarThreeColouringsVariableFactorBridge.P := pottsInputBitEncoding

/-- The polynomial-time program sending `(formula, answer)` to `answer / factor.run formula`. -/
noncomputable def positiveOneInThreeVariableFactorRecoverProgram
    (factor : Program PositiveOneInThreeCNF ℕ S N) :
    Program (PositiveOneInThreeCNF × ℕ) ℕ
      (prodBitEncoding S N) N := by
  let Input := prodBitEncoding S N
  let source : Program _ _ Input S := projectFirst S N
  let answer : Program _ _ Input N := projectSecond S N
  let divisor : Program _ _ Input N := factor.comp source
  let quotient := naturalDivMod.comp (answer.fanout divisor)
  exact (projectFirst N N).comp quotient

/-- Running `positiveOneInThreeVariableFactorRecoverProgram` on `(formula, answer)` returns `answer
    / factor.run formula`. -/
@[simp] theorem positiveOneInThreeVariableFactorRecoverProgram_run
    (factor : Program PositiveOneInThreeCNF ℕ S N)
    (formula : PositiveOneInThreeCNF) (answer : ℕ) :
    (positiveOneInThreeVariableFactorRecoverProgram factor).run
      (formula, answer) = answer / factor.run formula := by
  simp [positiveOneInThreeVariableFactorRecoverProgram]

/-- The program recovery for positive one-in-three counting through a planar three-colouring
    compiler whose colouring count is the formula count times a computable positive factor. -/
noncomputable def positiveOneInThreeVariableFactorRecovery
    (compiler : Program PositiveOneInThreeCNF PlanarPottsInput S P)
    (factor : Program PositiveOneInThreeCNF ℕ S N)
    (hpositive : ∀ formula, 0 < factor.run formula)
    (hcount : ∀ formula,
      planarThreeColouringCount (compiler.run formula) =
        factor.run formula * PositiveOneInThreeCNF.count formula) :
    ProgramRecovery S P N N
      PositiveOneInThreeCNF.count
      planarThreeColouringCount where
  transformProgram := compiler
  recoverProgram := positiveOneInThreeVariableFactorRecoverProgram factor
  correct formula := by
    rw [positiveOneInThreeVariableFactorRecoverProgram_run,
      hcount formula]
    exact Nat.mul_div_cancel_left
      (PositiveOneInThreeCNF.count formula) (hpositive formula)

end SymPlGH.Problem
