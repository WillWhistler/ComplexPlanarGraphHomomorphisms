module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalTargetBitStreams
public import SymPlGH.Problem.Counting.CountingVerifierCanonicalFiniteLookupPostfix
public import SymPlGH.Problem.Counting.CountingBooleanPostfixConjunction

/-!
# Direct physical postfix printer for the canonical accepting final row

The accepting halt configuration has a one-symbol output stack, so
every source-paid stack width contains it. Whether its alphabet is
supported by the verifier's finite one-hot code is fixed with the
verifier. An unsupported target yields the literal false stream; a
supported target uses the checked physical target-literal rows and
the physical big-conjunction assembler.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalFinalRelationPostfix

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.TM2CanonicalTargetLiteral
open SymPlGH.Problem.VerifierCanonicalInitialBitStreams

abbrev N_countingVerifierCanonicalFinalRelationPostfix := natBitEncoding
abbrev T_countingVerifierCanonicalFinalRelationPostfix := prodBitEncoding N_countingVerifierCanonicalFinalRelationPostfix N_countingVerifierCanonicalFinalRelationPostfix
abbrev L_countingVerifierCanonicalFinalRelationPostfix := listBitEncoding T_countingVerifierCanonicalFinalRelationPostfix
abbrev B_countingVerifierCanonicalFinalRelationPostfix := bitstringEncoding

/-- Every stack of the fixed accepting halt configuration fits the
source-paid verifier width. -/
theorem halt_width
    (problem : CountingProblem)
    (source : List Bool)
    (k : problem.verifierMachine.tm.K) :
    ((problem.verifierBooleanHalt true).stk k).length ≤
      problem.verifierStackPolynomial.eval source.length := by
  have hpositive :=
    VerifierCanonicalFiniteLookupPostfix.stackWidth_positive
      problem source
  by_cases hk : k = problem.verifierMachine.tm.k₁
  · subst k
    simp [CountingProblem.verifierBooleanHalt,
      Turing.haltList, encodeBool]
    omega
  · simp [CountingProblem.verifierBooleanHalt,
      Turing.haltList, hk]

/-- Direct canonical formula for the fixed accepting final row. -/
noncomputable def formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    BooleanExpression
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length)) :=
  if hsupport :
      SymPlGH.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (SymPlGH.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true) then
    BooleanExpression.bigAnd
      ((bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
          (literal problem.verifierMachine.tm palette
            (problem.verifierStackPolynomial.eval source.length)
            ⟨problem.verifierBooleanHalt true,
              hsupport, halt_width problem source⟩))
  else .falseExpr

/-- Actual source-to-postfix machine for the canonical accepting
final-row relation. The fixed support test is resolved when the
verifier-specific program is constructed. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (ℕ × ℕ)) B_countingVerifierCanonicalFinalRelationPostfix L_countingVerifierCanonicalFinalRelationPostfix :=
  if SymPlGH.Problem.TM2FiniteAlphabet.CfgSupported
      problem.verifierMachine.tm
      (SymPlGH.Problem.TM2FiniteAlphabet.machineReachableSymbols
        problem.verifierMachine.tm)
      (problem.verifierBooleanHalt true) then
    PostfixConjunction.program.comp
      (VerifierCanonicalTargetBitStreams.program
        problem palette
        (problem.verifierBooleanHalt true))
  else constant B_countingVerifierCanonicalFinalRelationPostfix L_countingVerifierCanonicalFinalRelationPostfix [(0, 0)]

/-- The final relation program writes the postfix tokens of the accepting final-row formula. -/
theorem program_formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (formula problem palette source).postfixTokens := by
  by_cases hsupport :
      SymPlGH.Problem.TM2FiniteAlphabet.CfgSupported
        problem.verifierMachine.tm
        (SymPlGH.Problem.TM2FiniteAlphabet.machineReachableSymbols
          problem.verifierMachine.tm)
        (problem.verifierBooleanHalt true)
  · simp only [program, formula, dite_eq_left hsupport,
      ite_eq_left hsupport]
    change PostfixConjunction.program.run
      ((VerifierCanonicalTargetBitStreams.program
        problem palette
        (problem.verifierBooleanHalt true)).run source) = _
    rw [VerifierCanonicalTargetBitStreams.program_literals
      problem palette (problem.verifierBooleanHalt true)
      source ⟨hsupport, halt_width problem source⟩]
    rw [PostfixConjunction.program_run,
      PostfixConjunction.postfixTokens_bigAnd]
    simp only [List.map_map, Function.comp_def]
  · simp [program, formula, hsupport,
      BooleanExpression.postfixTokens]

end SymPlGH.Problem.VerifierCanonicalFinalRelationPostfix
