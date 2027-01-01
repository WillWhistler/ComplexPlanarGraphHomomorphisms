module

public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedOppositeValue
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Symmetric-block GH from two oriented block queries

On a connected nonempty host with a supplied bipartition, the
symmetric-block GH value is the sum of the two oriented `T(B)` values.
The second query is the publicly written shore swap of the first.
This reduction takes a typed host; an arbitrary GH graph requires a
separate bipartition compiler.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

abbrev TwoSortedConnectedReverse.Source := ConnectedHostNonemptyPlaneInput
open TwoSortedConnectedReverse
abbrev TwoSortedConnectedReverse.sourceBits := connectedHostPublicBits
abbrev TwoSortedConnectedReverse.queryBits := publicInputBits

abbrev TwoSortedConnectedReverse.answerBits {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.field.toValueCodecPresentation

/-- Issue the original typed graph and its shore swap as an ordered
two-query batch. -/
def connectedBlockReverseQueriesProgram :
    Program Source (List PlaneInput) sourceBits
      (SymPlGH.listBitEncoding queryBits) := by
  let original := Program.eraseSubtype publicInputBits ConnectedHostNonempty
  let first := (singletonFramedList queryBits).comp original
  let second := (singletonFramedList queryBits).comp
    (PlaneInput.swapShoresProgram.comp original)
  exact ((appendFramedList queryBits).comp
    (first.fanout second)).transport
    (fun input => [input.val, input.val.swapShores])
    (by intro input; rfl)

/-- The reverse queries of a connected input are the input and the input with its shores swapped. -/
@[simp] theorem connectedBlockReverseQueriesProgram_run
    (input : Source) :
    connectedBlockReverseQueriesProgram.run input =
      [input.val, input.val.swapShores] := rfl

/-- Read both exact answers and add them in the fixed field's public
rational-coordinate encoding. -/
def connectedBlockReverseRecoveryProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (Source × List P.field.K) P.field.K
      (SymPlGH.prodBitEncoding sourceBits
        (SymPlGH.listBitEncoding (answerBits P)))
      (answerBits P) := by
  let V := answerBits P
  let L := SymPlGH.listBitEncoding V
  let I := SymPlGH.prodBitEncoding sourceBits L
  let answers := projectSecond sourceBits L
  let firstIndex := constant I SymPlGH.natBitEncoding 0
  let secondIndex := constant I SymPlGH.natBitEncoding 1
  let first := (selectFramedListGetD V 0).comp
    (firstIndex.fanout answers)
  let second := (selectFramedListGetD V 0).comp
    (secondIndex.fanout answers)
  exact ((SymPlGH.Bridge.bitizedFieldAdditionProgram
      P.field.toValueCodecPresentation).comp
    (first.fanout second)).transport
    (fun input =>
      input.2[0]?.getD 0 + input.2[1]?.getD 0)
    (by intro input; rfl)

/-- Running `connectedBlockReverseRecoveryProgram` on `(input, answers)` returns `answers[0]?.getD
    0 + answers[1]?.getD 0`. -/
@[simp] theorem connectedBlockReverseRecoveryProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : Source) (answers : List P.field.K) :
    (connectedBlockReverseRecoveryProgram P).run (input, answers) =
      answers[0]?.getD 0 + answers[1]?.getD 0 := rfl

/-- Costed two-query recovery of symmetric-block GH on a supplied
connected nonempty two-sorted host. -/
def connectedBlockReverseFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery sourceBits queryBits
      (answerBits P) (answerBits P)
      (fun input : Source =>
        value P.symmetricBlockPresentation input.val.toOrdinaryInput)
      (bareValue P) := by
  let queryProgram := connectedBlockReverseQueriesProgram
  let recoveryProgram := connectedBlockReverseRecoveryProgram P
  exact {
    toFiniteQuery := {
      queries := queryProgram.run
      recover := fun input answers => recoveryProgram.run (input, answers)
      correct := by
        intro input
        change (connectedBlockReverseRecoveryProgram P).run
          (input, (connectedBlockReverseQueriesProgram.run input).map
            (bareValue P)) =
          value P.symmetricBlockPresentation input.val.toOrdinaryInput
        rw [connectedBlockReverseQueriesProgram_run,
          connectedBlockReverseRecoveryProgram_run]
        simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        exact (input.val.symmetricBlock_value_eq_bareValue_add_swapped
          P input.property.1 input.property.2).symm
    }
    queryProgram := queryProgram
    recoveryProgram := recoveryProgram
    queryProgram_run := by intro _; rfl
    recoveryProgram_run := by intro _; rfl
  }

end
end SymPlGH.TwoSorted
