module

public import SymPlGH.Problem.Bipartite.BipartiteConnectedTransport
public import SymPlGH.Reduction.StructuredFiniteQueryPrecompose
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Connected public symmetric-block GH to two-sorted block queries

The costed public bipartition compiler feeds the two-query
connected block reduction. A connectedness proof is erased from the
word, and the exact source-value equality transports the reduction to
the original public GH instance.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

/-- The graph of the input is connected. -/
def ConnectedProperBipartite (input : ProperBipartiteInput) : Prop :=
  (input.val.val.toGraph
    (Classical.choose input.val.property)).Preconnected

/-- Connected properly bipartite inputs. -/
abbrev ConnectedProperBipartiteInput :=
  {input : ProperBipartiteInput // ConnectedProperBipartite input}

/-- The bit encoding of `ConnectedProperBipartiteInput`. -/
def connectedProperBipartiteBits :
    SymPlGH.BitEncoding ConnectedProperBipartiteInput :=
  SymPlGH.BitEncoding.restrict
    properBipartiteInputBits.toFinEncoding
    ConnectedProperBipartite

/-- The compiled official graph carries the connected-host promise,
including the empty graph. -/
def connectedProperBipartiteTypedProgram :
    Program ConnectedProperBipartiteInput
      ConnectedHostPlaneInput
      connectedProperBipartiteBits
      connectedHostGeneralBits := by
  let raw := properBipartiteTypedInputProgram.restrictInput
    (predicate := ConnectedProperBipartite)
  have hcert : ∀ input : ConnectedProperBipartiteInput,
      ConnectedHost (raw.run input) := by
    intro input
    exact properBipartiteTypedInput_preconnected
      input.val input.property
  exact raw.certifyOutput hcert

/-- The connected bipartite typed program returns the proper bipartite typed input of the graph. -/
@[simp] theorem connectedProperBipartiteTypedProgram_run_val
    (input : ConnectedProperBipartiteInput) :
    (connectedProperBipartiteTypedProgram.run input).val =
      properBipartiteTypedInput input.val := rfl

abbrev BipartiteConnectedReduction.AnswerBits {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.field.toValueCodecPresentation
open BipartiteConnectedReduction

/-- On a supplied connected proper public bipartition, symmetric-block
GH reduces by two costed queries to bare `T(B)`, with exact fixed-field
recovery and an empty-graph branch. -/
def connectedProperBlockReverseFiniteQuery
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours) :
    StructuredFiniteQuery connectedProperBipartiteBits
      SymPlGH.TwoSorted.publicInputBits
      (AnswerBits P) (AnswerBits P)
      (fun input : ConnectedProperBipartiteInput =>
        value P.symmetricBlockPresentation input.val.val)
      (bareValue P) := by
  let reduction :=
    (connectedBlockReverseAllFiniteQuery P).precomposeInput
      connectedProperBipartiteTypedProgram
  have hvalue :
      (fun input : ConnectedProperBipartiteInput =>
        value P.symmetricBlockPresentation
          (connectedProperBipartiteTypedProgram.run input).val.toOrdinaryInput) =
      (fun input : ConnectedProperBipartiteInput =>
        value P.symmetricBlockPresentation input.val.val) := by
    funext input
    exact properBipartiteTypedInput_symmetricBlock_value_eq
      P input.val
  exact hvalue ▸ reduction

end
end SymPlGH.GHStatement
