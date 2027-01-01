module

public import SymPlGH.Problem.Binary.BinaryMixedHolantSingletonProgram
public import SymPlGH.Problem.Binary.BinaryMixedHolantResponseSize
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Regular singleton hardness inside mixed Boolean Holant

The literal one-roster word compiler turns a regular single-signature
query into a mixed-arity labelled query. The conversion preserves the
exact field answer, and the mixed source has the output-size bound needed
for adaptive substitution.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact PlanarHom.Complexity

/-- One paid query embeds the regular singleton source into the labelled
mixed-arity source, with the same exact field answer. -/
noncomputable def binaryMixedHolantSingletonFiniteQuery
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2) :
    StructuredFiniteQuery
      (regularPublicBits f.arity)
      (binaryMixedHolantBits E [f])
      (numberFieldEncoding E.planarHomBasis).toFinEncoding
      (numberFieldEncoding E.planarHomBasis).toFinEncoding
      (regularBinarySignatureValue E f)
      (binaryMixedHolantValue E [f]) := by
  let F := (numberFieldEncoding E.planarHomBasis).toFinEncoding
  let reduction : ProgramRecovery
      (regularPublicBits f.arity) (binaryMixedHolantBits E [f]) F F
      (regularBinarySignatureValue E f)
      (binaryMixedHolantValue E [f]) := {
    transformProgram := by
      rw [← binaryMixedHolantSingletonProgram_inputBits]
      exact binaryMixedHolantSingletonProgram E f
    recoverProgram := projectSecond (regularPublicBits f.arity) F
    correct := by
      intro input
      exact binaryMixedHolantSingletonProgram_value E f input
  }
  exact reduction.toStructuredFiniteQuery 0

/-- The singleton finite query asks the single mixed Holant instance built from the input. -/
@[simp] theorem binaryMixedHolantSingletonFiniteQuery_queries
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : RegularPlaneGraphInput f.arity) :
    (binaryMixedHolantSingletonFiniteQuery E f).queries input =
      [binaryMixedHolantSingleton E f input] := by
  simp only [binaryMixedHolantSingletonFiniteQuery,
    ProgramRecovery.toStructuredFiniteQuery_queries, List.singleton_inj]
  change (binaryMixedHolantSingletonProgram E f).run input =
    binaryMixedHolantSingleton E f input
  exact binaryMixedHolantSingletonProgram_run E f input

end SymPlGH.GHStatement
