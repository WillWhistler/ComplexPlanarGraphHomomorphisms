module

public import SymPlGH.Problem.TwoSorted.TwoSortedTaggedPublicValue
public import SymPlGH.Complexity.Structured.Conditional
public import PlanarHom.LocalProgramBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Connected tagged component to public GH queries

The intrinsic root label is read by a costed Boolean machine. It selects
one of two fixed rooted-colour query batches on the exact public graph
written by the tagged-component program.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

abbrev TwoSortedTaggedFiniteQuery.queryBits :=
  SymPlGH.GHStatement.publicInputBits.toFinEncoding
open TwoSortedTaggedFiniteQuery

abbrev TwoSortedTaggedFiniteQuery.answerBits {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.symmetricBlockPresentation.field.toValueCodecPresentation

/-- The intrinsic root shore is read from its reserved unary record. -/
def taggedRootSideProgram :
    Program TaggedComponent Bool
      taggedComponentBits boolBitEncoding := by
  have hraw : FP
      (MixedCode.encoding.restrict connectedTypedGraph)
      BitEncoding.bool
      (fun code : TaggedComponent => rootSide code.val) :=
    FP.transportInput Subtype.val (by intro _; rfl)
      fp_rootSide
  exact hraw.toLocalProgram boolBitEncoding
    (by intro b; simp [BitEncoding.bool])

/-- Running `taggedRootSideProgram` on `code` returns `rootSide code.val`. -/
@[simp] theorem taggedRootSideProgram_run
    (code : TaggedComponent) :
    taggedRootSideProgram.run code = rootSide code.val := rfl

def TwoSortedTaggedFiniteQuery.leftReduction
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery taggedComponentBits queryBits
      (answerBits P) (answerBits P)
      (fun code : TaggedComponent =>
        selectedRootedValueAtZero
          P.symmetricBlockPresentation
          (sideColourSet (leftColours := leftColours)
            (rightColours := rightColours) false)
          code.publicRootInput)
      (value P.symmetricBlockPresentation) :=
  (selectedRootedFiniteQuery P.symmetricBlockPresentation
    (sideColourSet (leftColours := leftColours)
      (rightColours := rightColours) false)).precomposeInput
        taggedComponentPublicInputProgram

def TwoSortedTaggedFiniteQuery.rightReduction
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery taggedComponentBits queryBits
      (answerBits P) (answerBits P)
      (fun code : TaggedComponent =>
        selectedRootedValueAtZero
          P.symmetricBlockPresentation
          (sideColourSet (leftColours := leftColours)
            (rightColours := rightColours) true)
          code.publicRootInput)
      (value P.symmetricBlockPresentation) :=
  (selectedRootedFiniteQuery P.symmetricBlockPresentation
    (sideColourSet (leftColours := leftColours)
      (rightColours := rightColours) true)).precomposeInput
        taggedComponentPublicInputProgram

/-- Issue exactly the rooted-query batch selected by the source-paid
intrinsic root tag. -/
def taggedComponentQueriesProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program TaggedComponent (List PlaneGraphInput)
      taggedComponentBits
      (SymPlGH.listBitEncoding queryBits) := by
  let L := SymPlGH.listBitEncoding queryBits
  exact (selectByBool L).comp
    (taggedRootSideProgram.fanout
      ((rightReduction P).queryProgram.fanout
        (leftReduction P).queryProgram))

/-- Running `taggedComponentQueriesProgram` on `code` returns `if rootSide code.val then
    (rightReduction P).queries code else (leftReduction P).queries code`. -/
@[simp] theorem taggedComponentQueriesProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (code : TaggedComponent) :
    (taggedComponentQueriesProgram P).run code =
      if rootSide code.val then
        (rightReduction P).queries code
      else (leftReduction P).queries code := by
  simp [taggedComponentQueriesProgram, Program.comp_run,
    Program.fanout_run, selectByBool_run,
    taggedRootSideProgram_run,
    (rightReduction P).queryProgram_run,
    (leftReduction P).queryProgram_run]

/-- Recover the selected rooted sum from the chosen query batch. -/
def taggedComponentRecoveryProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program
      (TaggedComponent ×
        List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      P.symmetricBlockPresentation.field.toValueCodecPresentation.K
      (SymPlGH.prodBitEncoding taggedComponentBits
        (SymPlGH.listBitEncoding (answerBits P)))
      (answerBits P) := by
  let V := answerBits P
  let L := SymPlGH.listBitEncoding V
  let source : Program
      (TaggedComponent ×
        List P.symmetricBlockPresentation.field.toValueCodecPresentation.K)
      TaggedComponent
      (SymPlGH.prodBitEncoding taggedComponentBits L)
      taggedComponentBits :=
    projectFirst taggedComponentBits L
  let flag := taggedRootSideProgram.comp source
  exact (selectByBool V).comp
    (flag.fanout
      ((rightReduction P).recoveryProgram.fanout
        (leftReduction P).recoveryProgram))

/-- The tagged recovery uses the right reduction for right roots and the left reduction otherwise. -/
@[simp] theorem taggedComponentRecoveryProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (code : TaggedComponent)
    (answers : List
      P.symmetricBlockPresentation.field.toValueCodecPresentation.K) :
    (taggedComponentRecoveryProgram P).run (code, answers) =
      if rootSide code.val then
        (rightReduction P).recover code answers
      else (leftReduction P).recover code answers := by
  simp [taggedComponentRecoveryProgram, Program.comp_run,
    Program.fanout_run, selectByBool_run,
    taggedRootSideProgram_run,
    (rightReduction P).recoveryProgram_run,
    (leftReduction P).recoveryProgram_run]

/-- One source-paid nonadaptive reduction computes every connected
tagged block component through public planar GH queries. -/
def taggedComponentFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery taggedComponentBits queryBits
      (answerBits P) (answerBits P)
      (taggedComponentValue P ∘ Subtype.val)
      (value P.symmetricBlockPresentation) := by
  let left := leftReduction P
  let right := rightReduction P
  let queryProgram := taggedComponentQueriesProgram P
  let recoveryProgram := taggedComponentRecoveryProgram P
  exact {
    toFiniteQuery := {
      queries := queryProgram.run
      recover := fun code answers =>
        recoveryProgram.run (code, answers)
      correct := by
        intro code
        rw [taggedComponentQueriesProgram_run,
          taggedComponentRecoveryProgram_run]
        cases htag : rootSide code.val with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hvalue :
                selectedRootedValueAtZero
                  P.symmetricBlockPresentation
                  (sideColourSet (leftColours := leftColours)
                    (rightColours := rightColours) false)
                  code.publicRootInput =
                taggedComponentValue P code.val := by
              simpa only [htag] using
                (code.value_eq_publicRooted P).symm
            exact (left.correct code).trans hvalue
        | true =>
            simp only [↓reduceIte]
            have hvalue :
                selectedRootedValueAtZero
                  P.symmetricBlockPresentation
                  (sideColourSet (leftColours := leftColours)
                    (rightColours := rightColours) true)
                  code.publicRootInput =
                taggedComponentValue P code.val := by
              simpa only [htag] using
                (code.value_eq_publicRooted P).symm
            exact (right.correct code).trans hvalue
    }
    queryProgram := queryProgram
    recoveryProgram := recoveryProgram
    queryProgram_run := by intro _; rfl
    recoveryProgram_run := by intro _; rfl
  }

end
end SymPlGH.TwoSorted
