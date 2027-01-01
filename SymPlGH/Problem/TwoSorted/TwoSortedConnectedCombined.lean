module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedBranchMachine
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.Conditional

/-!
# One connected two-sorted block reduction

The left and right root-colour restrictions use fixed planar query
polynomials. Both batches are issued, their answer rows are split at the
computed length of the first batch, and the input-paid left-shore test
selects the correct recovered value.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

abbrev TwoSortedConnectedCombined.Source := ConnectedHostNonemptyPlaneInput
open TwoSortedConnectedCombined
abbrev TwoSortedConnectedCombined.Query := PlaneGraphInput

abbrev TwoSortedConnectedCombined.sourceBits := connectedHostPublicBits
abbrev TwoSortedConnectedCombined.queryBits := SymPlGH.GHStatement.publicInputBits.toFinEncoding

abbrev TwoSortedConnectedCombined.answerBits {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.symmetricBlockPresentation.field.toValueCodecPresentation

def TwoSortedConnectedCombined.leftReduction {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery sourceBits queryBits
      (answerBits P) (answerBits P)
      (fun input : Source =>
        (selectedRootedValueAtZero P.symmetricBlockPresentation
          (coloursOnSide leftColours rightColours false)
          input.toConnectedOrdinary :
          P.symmetricBlockPresentation.field.toValueCodecPresentation.K))
      (fun input =>
        (value P.symmetricBlockPresentation input :
          P.symmetricBlockPresentation.field.toValueCodecPresentation.K)) :=
  connectedHostSelectedFiniteQuery P false

def TwoSortedConnectedCombined.rightReduction {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery sourceBits queryBits
      (answerBits P) (answerBits P)
      (fun input : Source =>
        (selectedRootedValueAtZero P.symmetricBlockPresentation
          (coloursOnSide leftColours rightColours true)
          input.toConnectedOrdinary :
          P.symmetricBlockPresentation.field.toValueCodecPresentation.K))
      (fun input =>
        (value P.symmetricBlockPresentation input :
          P.symmetricBlockPresentation.field.toValueCodecPresentation.K)) :=
  connectedHostSelectedFiniteQuery P true

/-- Both fixed query batches are written as one ordered framed list. -/
def connectedHostQueriesProgram {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program Source (List Query)
      sourceBits (SymPlGH.listBitEncoding queryBits) :=
  (appendFramedList queryBits).comp
    ((leftReduction P).queryProgram.fanout
      (rightReduction P).queryProgram)

/-- Running `connectedHostQueriesProgram` on `input` returns `(leftReduction P).queries input ++
    (rightReduction P).queries input`. -/
@[simp] theorem connectedHostQueriesProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) (input : Source) :
    (connectedHostQueriesProgram P).run input =
      (leftReduction P).queries input ++
        (rightReduction P).queries input := by
  simp only [connectedHostQueriesProgram, Program.comp_run,
    appendFramedList_run, Program.fanout_run]
  rw [(leftReduction P).queryProgram_run input,
    (rightReduction P).queryProgram_run input]

/-- The answer row is split using the physically computed length of the
left query batch; the split is valid for arbitrary answer rows. -/
def connectedHostSplitAnswersProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (Source × List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      (List P.symmetricBlockPresentation.field.toValueCodecPresentation.K ×
        List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      (SymPlGH.prodBitEncoding sourceBits
        (SymPlGH.listBitEncoding (answerBits P)))
      (SymPlGH.prodBitEncoding
        (SymPlGH.listBitEncoding (answerBits P))
        (SymPlGH.listBitEncoding (answerBits P))) := by
  let L := SymPlGH.listBitEncoding (answerBits P)
  let I := SymPlGH.prodBitEncoding sourceBits L
  let source : Program (Source × List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      Source I sourceBits := projectFirst sourceBits L
  let answers : Program (Source × List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      (List P.symmetricBlockPresentation.field.toValueCodecPresentation.K) I L :=
    projectSecond sourceBits L
  let length : Program Source ℕ sourceBits SymPlGH.natBitEncoding :=
    (lengthFramedList queryBits).comp (leftReduction P).queryProgram
  exact (splitAtFramedList (answerBits P)).comp
    ((length.comp source).fanout answers)

/-- The answers are split into those of the left reduction and the rest. -/
@[simp] theorem connectedHostSplitAnswersProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : Source) (answers : List P.symmetricBlockPresentation.field.toValueCodecPresentation.K) :
    (connectedHostSplitAnswersProgram P).run (input, answers) =
      (answers.take ((leftReduction P).queries input).length,
       answers.drop ((leftReduction P).queries input).length) := by
  simp only [connectedHostSplitAnswersProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    lengthFramedList_run, splitAtFramedList_run]
  rw [(leftReduction P).queryProgram_run input]

/-- Both exact recoveries are computed, then the costed root-shore bit
selects the declared orientation's answer. -/
def connectedHostRecoveryProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program
      (Source × List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      P.symmetricBlockPresentation.field.toValueCodecPresentation.K
      (SymPlGH.prodBitEncoding sourceBits
        (SymPlGH.listBitEncoding (answerBits P)))
      (answerBits P) := by
  let V := answerBits P
  let L := SymPlGH.listBitEncoding V
  let I := SymPlGH.prodBitEncoding sourceBits L
  let source : Program
      (Source × List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      Source I sourceBits := projectFirst sourceBits L
  let split := connectedHostSplitAnswersProgram P
  let leftAnswers := (projectFirst L L).comp split
  let rightAnswers := (projectSecond L L).comp split
  let leftValue := (leftReduction P).recoveryProgram.comp
    (source.fanout leftAnswers)
  let rightValue := (rightReduction P).recoveryProgram.comp
    (source.fanout rightAnswers)
  let leftFlag :=
    ConnectedHostNonemptyPlaneInput.leftPositiveProgram.comp source
  exact (selectByBool V).comp
    (leftFlag.fanout (leftValue.fanout rightValue))

/-- The recovery uses the left reduction when there is a left vertex and the right reduction
    otherwise. -/
@[simp] theorem connectedHostRecoveryProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : Source)
    (answers : List P.symmetricBlockPresentation.field.toValueCodecPresentation.K) :
    (connectedHostRecoveryProgram P).run (input, answers) =
      if 0 < input.val.val.leftVertices then
        (leftReduction P).recover input
          (answers.take ((leftReduction P).queries input).length)
      else
        (rightReduction P).recover input
          (answers.drop ((leftReduction P).queries input).length) := by
  simp only [connectedHostRecoveryProgram, Program.comp_run,
    Program.fanout_run, selectByBool_run, projectFirst_run,
    connectedHostSplitAnswersProgram_run,
    projectSecond_run,
    ConnectedHostNonemptyPlaneInput.leftPositiveProgram_run,
    (leftReduction P).recoveryProgram_run,
    (rightReduction P).recoveryProgram_run]
  split_ifs <;> simp_all

theorem TwoSortedConnectedCombined.take_map_append {α β : Type}
    (xs ys : List α) (f : α → β) :
    (List.map f (xs ++ ys)).take xs.length = List.map f xs := by
  have hlen : (List.map f xs).length = xs.length := List.length_map f
  rw [List.map_append, ← hlen,
    List.take_append_of_le_length (le_refl _), List.take_length]

theorem TwoSortedConnectedCombined.drop_map_append {α β : Type}
    (xs ys : List α) (f : α → β) :
    (List.map f (xs ++ ys)).drop xs.length = List.map f ys := by
  have hlen : (List.map f xs).length = xs.length := List.length_map f
  rw [List.map_append, ← hlen,
    List.drop_append_of_le_length (le_refl _)]
  simp

/-- One checked nonadaptive finite-query reduction for every connected
nonempty bare `T(B)` instance, with no choice of root shore supplied by
the caller. -/
def connectedHostFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery
      sourceBits queryBits (answerBits P) (answerBits P)
      (fun input : Source => bareValue P input.val)
      (value P.symmetricBlockPresentation) := by
  let left := leftReduction P
  let right := rightReduction P
  let queryProgram := connectedHostQueriesProgram P
  let recoveryProgram := connectedHostRecoveryProgram P
  exact {
    toFiniteQuery := {
      queries := queryProgram.run
      recover := fun input answers => recoveryProgram.run (input, answers)
      correct := by
        intro input
        rw [connectedHostQueriesProgram_run,
          connectedHostRecoveryProgram_run]
        by_cases hleft : 0 < input.val.val.leftVertices
        · simp only [hleft, ↓reduceIte]
          have htake := congrArg (left.recover input)
            (take_map_append (left.queries input)
              (right.queries input) (value P.symmetricBlockPresentation))
          have hvalue :
              selectedRootedValueAtZero P.symmetricBlockPresentation
                (coloursOnSide leftColours rightColours false)
                input.toConnectedOrdinary = bareValue P input.val := by
            have h := (connectedHost_bareValue_eq_selectedRooted P input).symm
            simp only [hleft, ↓reduceIte] at h
            exact h
          exact htake.trans ((left.correct input).trans hvalue)
        · simp only [hleft, ↓reduceIte]
          have hdrop := congrArg (right.recover input)
            (drop_map_append (left.queries input)
              (right.queries input) (value P.symmetricBlockPresentation))
          have hvalue :
              selectedRootedValueAtZero P.symmetricBlockPresentation
                (coloursOnSide leftColours rightColours true)
                input.toConnectedOrdinary = bareValue P input.val := by
            have h := (connectedHost_bareValue_eq_selectedRooted P input).symm
            simp only [hleft, ↓reduceIte] at h
            exact h
          exact hdrop.trans ((right.correct input).trans hvalue)
    }
    queryProgram := queryProgram
    recoveryProgram := recoveryProgram
    queryProgram_run := by intro _; rfl
    recoveryProgram_run := by intro _; rfl
  }

end
end SymPlGH.TwoSorted
