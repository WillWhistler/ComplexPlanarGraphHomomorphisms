module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedTotalRouting
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Bare block reduction on every connected host

For a nonempty connected two-sorted host, the selected-root query batch
recovers the declared rectangular-block value. The empty host emits no
queries and recovers one. A public-word vertex test selects the branches
in both the query writer and the recovery program.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

abbrev TwoSortedConnectedAll.Source := ConnectedHostPlaneInput
open TwoSortedConnectedAll
abbrev TwoSortedConnectedAll.Query := PlaneGraphInput
abbrev TwoSortedConnectedAll.sourceBits := connectedHostGeneralBits
abbrev TwoSortedConnectedAll.queryBits := SymPlGH.GHStatement.publicInputBits.toFinEncoding

abbrev TwoSortedConnectedAll.answerBits {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.symmetricBlockPresentation.field.toValueCodecPresentation

def TwoSortedConnectedAll.routedReduction {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery sourceBits queryBits
      (answerBits P) (answerBits P)
      (fun input : Source => bareValue P input.routedNonempty.val)
      (value P.symmetricBlockPresentation) := by
  simpa only [ConnectedHostPlaneInput.routedNonemptyProgram_run] using
    (connectedHostFiniteQuery P).precomposeInput
      ConnectedHostPlaneInput.routedNonemptyProgram

/-- The query writer suppresses the internal singleton's batch at an
empty host. Both branches are selected by a costed public-word test. -/
def connectedHostAllQueriesProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program Source (List Query) sourceBits
      (SymPlGH.listBitEncoding queryBits) := by
  let Q := SymPlGH.listBitEncoding queryBits
  let candidate := (routedReduction P).queryProgram
  let empty := constant sourceBits Q ([] : List Query)
  exact ((selectByBool Q).comp
    (ConnectedHostPlaneInput.hasVertexProgram.fanout
      (candidate.fanout empty))).transport
    (fun input =>
      if 0 < input.val.val.leftVertices + input.val.val.rightVertices then
        (routedReduction P).queries input else [])
    (by
      intro input
      change
        (if decide (0 < input.val.val.leftVertices +
            input.val.val.rightVertices) then
          candidate.run input else []) =
        (if 0 < input.val.val.leftVertices +
            input.val.val.rightVertices then
          (routedReduction P).queries input else [])
      rw [(routedReduction P).queryProgram_run input]
      split_ifs <;> simp_all)

/-- The all-hosts query program uses the routed reduction on nonempty hosts and asks nothing
    otherwise. -/
@[simp] theorem connectedHostAllQueriesProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : Source) :
    (connectedHostAllQueriesProgram P).run input =
      if 0 < input.val.val.leftVertices + input.val.val.rightVertices then
        (routedReduction P).queries input else [] := rfl

/-- The exact recovery program uses the same vertex test. At an empty
host it ignores the answer row and writes the fixed field element one. -/
def connectedHostAllRecoveryProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (Source × List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      P.symmetricBlockPresentation.field.toValueCodecPresentation.K
      (SymPlGH.prodBitEncoding sourceBits
        (SymPlGH.listBitEncoding (answerBits P)))
      (answerBits P) := by
  let V := answerBits P
  let L := SymPlGH.listBitEncoding V
  let I := SymPlGH.prodBitEncoding sourceBits L
  let source : Program
      (Source × List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      Source I sourceBits :=
    projectFirst sourceBits L
  let flag := ConnectedHostPlaneInput.hasVertexProgram.comp source
  let candidate := (routedReduction P).recoveryProgram
  let one := constant I V
    (1 : P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
  exact ((selectByBool V).comp
    (flag.fanout (candidate.fanout one))).transport
    (fun input =>
      if 0 < input.1.val.val.leftVertices +
          input.1.val.val.rightVertices then
        (routedReduction P).recover input.1 input.2 else 1)
    (by
      intro input
      change
        (if decide (0 < input.1.val.val.leftVertices +
            input.1.val.val.rightVertices) then
          candidate.run input else 1) =
        (if 0 < input.1.val.val.leftVertices +
            input.1.val.val.rightVertices then
          (routedReduction P).recover input.1 input.2 else 1)
      rw [(routedReduction P).recoveryProgram_run input]
      split_ifs <;> simp_all)

/-- The all-hosts recovery program uses the routed recovery on nonempty hosts and returns one
    otherwise. -/
@[simp] theorem connectedHostAllRecoveryProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : Source)
    (answers : List P.symmetricBlockPresentation.field.toValueCodecPresentation.K) :
    (connectedHostAllRecoveryProgram P).run (input, answers) =
      if 0 < input.val.val.leftVertices + input.val.val.rightVertices then
        (routedReduction P).recover input answers else 1 := rfl

end
end SymPlGH.TwoSorted
