module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedReverse
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedTotalRouting
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Reverse block reduction on every typed connected host

The connected nonempty two-query reduction is routed through its
nonempty promise. The empty host writes no queries and recovers one,
which is its exact symmetric-block GH value.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The GH value of a graph without vertices is one for every fixed
matrix and number of colours. -/
theorem value_eq_one_of_no_vertices {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (hzero : input.val.vertices = 0) :
    value P input = 1 := by
  have hedges : input.val.edges = [] := by
    cases hrow : input.val.edges with
    | nil => rfl
    | cons edge rest =>
        have hvalid := (Classical.choose input.property)
          ⟨0, by simp [hrow]⟩
        simp [hrow, hzero] at hvalid
  haveI : Unique (Fin input.val.vertices → Fin q) := by
    rw [hzero]
    infer_instance
  have hprod (assignment : Fin input.val.vertices → Fin q) :
      (∏ edge : Fin input.val.edges.length,
        P.interaction.table
          (assignment ((input.val.toGraph
            (Classical.choose input.property)).src edge))
          (assignment ((input.val.toGraph
            (Classical.choose input.property)).dst edge))) = 1 := by
    apply Finset.prod_eq_one
    intro edge _
    have hlt := edge.isLt
    simp [hedges] at hlt
  unfold value
  simp_rw [hprod]
  simp

end SymPlGH.GHStatement

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

abbrev TwoSortedConnectedReverseAll.Source := ConnectedHostPlaneInput
open TwoSortedConnectedReverseAll
abbrev TwoSortedConnectedReverseAll.sourceBits := connectedHostGeneralBits
abbrev TwoSortedConnectedReverseAll.queryBits := publicInputBits

abbrev TwoSortedConnectedReverseAll.answerBits {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.field.toValueCodecPresentation

def routedReverse {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery sourceBits queryBits
      (answerBits P) (answerBits P)
      (fun input : Source =>
        value P.symmetricBlockPresentation
          input.routedNonempty.val.toOrdinaryInput)
      (bareValue P) := by
  simpa only [ConnectedHostPlaneInput.routedNonemptyProgram_run] using
    (connectedBlockReverseFiniteQuery P).precomposeInput
      ConnectedHostPlaneInput.routedNonemptyProgram

/-- A typed empty host suppresses the internal singleton's reverse
queries. A nonempty host issues the original and swapped graph. -/
def connectedBlockReverseAllQueriesProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program Source (List PlaneInput) sourceBits
      (SymPlGH.listBitEncoding queryBits) := by
  let Q := SymPlGH.listBitEncoding queryBits
  let candidate := (routedReverse P).queryProgram
  let empty := constant sourceBits Q ([] : List PlaneInput)
  exact ((selectByBool Q).comp
    (ConnectedHostPlaneInput.hasVertexProgram.fanout
      (candidate.fanout empty))).transport
    (fun input =>
      if 0 < input.val.val.leftVertices + input.val.val.rightVertices then
        (routedReverse P).queries input else [])
    (by
      intro input
      change
        (if decide (0 < input.val.val.leftVertices +
            input.val.val.rightVertices) then
          candidate.run input else []) =
        (if 0 < input.val.val.leftVertices +
            input.val.val.rightVertices then
          (routedReverse P).queries input else [])
      rw [(routedReverse P).queryProgram_run input]
      split_ifs <;> simp_all)

/-- The reverse queries program returns the routed reverse queries of a nonempty input and nothing
    for the empty input. -/
@[simp] theorem connectedBlockReverseAllQueriesProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : Source) :
    (connectedBlockReverseAllQueriesProgram P).run input =
      if 0 < input.val.val.leftVertices + input.val.val.rightVertices then
        (routedReverse P).queries input else [] := rfl

/-- The reverse recovery adds the two supplied block answers on a
nonempty host, and writes one on the empty host. -/
def connectedBlockReverseAllRecoveryProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program
      (Source × List P.field.toValueCodecPresentation.K)
      P.field.toValueCodecPresentation.K
      (SymPlGH.prodBitEncoding sourceBits
        (SymPlGH.listBitEncoding (answerBits P)))
      (answerBits P) := by
  let V := answerBits P
  let L := SymPlGH.listBitEncoding V
  let I := SymPlGH.prodBitEncoding sourceBits L
  let source : Program
      (Source × List P.field.toValueCodecPresentation.K)
      Source I sourceBits := projectFirst sourceBits L
  let flag := ConnectedHostPlaneInput.hasVertexProgram.comp source
  let candidate := (routedReverse P).recoveryProgram
  let one := constant I V
    (1 : P.field.toValueCodecPresentation.K)
  exact ((selectByBool V).comp
    (flag.fanout (candidate.fanout one))).transport
    (fun input =>
      if 0 < input.1.val.val.leftVertices +
          input.1.val.val.rightVertices then
        (routedReverse P).recover input.1 input.2 else 1)
    (by
      intro input
      change
        (if decide (0 < input.1.val.val.leftVertices +
            input.1.val.val.rightVertices) then
          candidate.run input else 1) =
        (if 0 < input.1.val.val.leftVertices +
            input.1.val.val.rightVertices then
          (routedReverse P).recover input.1 input.2 else 1)
      rw [(routedReverse P).recoveryProgram_run input]
      split_ifs <;> simp_all)

/-- The reverse recovery uses the routed reverse reduction on nonempty hosts. -/
@[simp] theorem connectedBlockReverseAllRecoveryProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : Source)
    (answers : List P.field.toValueCodecPresentation.K) :
    (connectedBlockReverseAllRecoveryProgram P).run (input, answers) =
      if 0 < input.val.val.leftVertices + input.val.val.rightVertices then
        (routedReverse P).recover input answers else 1 := rfl

/-- One costed finite-query reduction computes symmetric-block GH
from bare `T(B)` on every supplied connected two-sorted host, including
the empty graph. -/
def connectedBlockReverseAllFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery sourceBits queryBits
      (answerBits P) (answerBits P)
      (fun input : Source =>
        value P.symmetricBlockPresentation input.val.toOrdinaryInput)
      (bareValue P) := by
  let R := routedReverse P
  let queryProgram := connectedBlockReverseAllQueriesProgram P
  let recoveryProgram := connectedBlockReverseAllRecoveryProgram P
  exact {
    toFiniteQuery := {
      queries := queryProgram.run
      recover := fun input answers => recoveryProgram.run (input, answers)
      correct := by
        intro input
        change (connectedBlockReverseAllRecoveryProgram P).run
          (input, List.map (bareValue P)
            ((connectedBlockReverseAllQueriesProgram P).run input)) =
          value P.symmetricBlockPresentation input.val.toOrdinaryInput
        rw [connectedBlockReverseAllQueriesProgram_run,
          connectedBlockReverseAllRecoveryProgram_run]
        by_cases h : 0 < input.val.val.leftVertices +
            input.val.val.rightVertices
        · simp only [h, ↓reduceIte]
          have hcorrect := R.correct input
          have hsame : input.routedNonempty.val = input.val :=
            input.routedNonempty_of_pos h
          simpa only [hsame] using hcorrect
        · simp only [h, ↓reduceIte]
          have hzero : input.val.toOrdinaryInput.val.vertices = 0 := by
            change input.val.val.leftVertices +
              input.val.val.rightVertices = 0
            omega
          exact (value_eq_one_of_no_vertices
            P.symmetricBlockPresentation
            input.val.toOrdinaryInput hzero).symm
    }
    queryProgram := queryProgram
    recoveryProgram := recoveryProgram
    queryProgram_run := by intro _; rfl
    recoveryProgram_run := by intro _; rfl
  }

end
end SymPlGH.TwoSorted
