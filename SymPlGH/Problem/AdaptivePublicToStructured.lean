module

public import SymPlGH.Problem.AdaptivePublicToStructuredCost

/-!
# Public adaptive GH reductions in the structured compiler

Every field of the public adaptive reduction is transported to the fixed
binary number-field and framed-list encodings used by structured oracle
composition. The semantic next and recovery functions are unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

variable {q : ℕ} (P : Presentation q)
variable {source : List Bool → ℕ}

/-- A public adaptive GH reduction is a fixed-field structured adaptive
reduction with the same oracle calls and source result. -/
def AdaptiveOracleReduction.toGHStructured
    (initial : AdaptiveOracleReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source) :
    StructuredAdaptiveFiniteQuery
      bitstringEncoding publicInputBits.toFinEncoding
      natBitEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      source (value P) where
  toAdaptiveFiniteQuery := {
    next := initial.next
    recover := initial.recover
    rounds := fun input => initial.roundPolynomial.eval input.length
    correct := by
      intro input
      rw [← ghAdaptiveTrace_eq_structured]
      exact initial.correct input
  }
  roundPolynomial := initial.roundPolynomial
  rounds_eq := by
    intro input
    simp only [bitstringEncoding_size]
  nextProgram :=
    AdaptiveOracleReduction.ghStructuredNextProgram P initial
  nextProgram_run :=
    AdaptiveOracleReduction.ghStructuredNextProgram_run P initial
  recoveryProgram :=
    AdaptiveOracleReduction.ghStructuredRecoveryProgram P initial
  recoveryProgram_run :=
    AdaptiveOracleReduction.ghStructuredRecoveryProgram_run P initial
  queryBitBound :=
    AdaptiveOracleReduction.gh_structured_query_bit_bound P initial
  responseBitBound :=
    AdaptiveOracleReduction.gh_structured_response_bit_bound P initial

end SymPlGH.GHStatement
