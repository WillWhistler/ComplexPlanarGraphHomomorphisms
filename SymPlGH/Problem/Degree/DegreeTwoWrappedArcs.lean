module

public import SymPlGH.Problem.Projected.ProjectedCornerPairOpen
public import SymPlGH.Problem.Degree.DegreeTwoProjectedBareArcs

/-!
# Read both M2 intervals after opening the numbered endpoint controls

The root controls mark the retained and retired ends of the
inverse face interval. Their two openings retain all original
flags and give the new strip registry for the saved middle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.Record.ProjectedHostCornerContext

abbrev N_degreeTwoWrappedArcs := natBitEncoding
abbrev DegreeTwoWrappedArcs.Names := listBitEncoding N_degreeTwoWrappedArcs
open DegreeTwoWrappedArcs
abbrev DegreeTwoWrappedArcs.Tape := listBitEncoding projectedHostTokenBits
abbrev Row_degreeTwoWrappedArcs := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_degreeTwoWrappedArcs := listBitEncoding Row_degreeTwoWrappedArcs
abbrev DegreeTwoWrappedArcs.Banks := prodBitEncoding Rows_degreeTwoWrappedArcs Rows_degreeTwoWrappedArcs
abbrev DegreeTwoWrappedArcs.Step := fieldedCheckerboardStepBits
abbrev Mark_degreeTwoWrappedArcs := liveHostProjectorMarkBits
abbrev Args_degreeTwoWrappedArcs := prodBitEncoding Step Banks
abbrev Open := projectedCornerPairOpenOutputBits
abbrev DegreeTwoWrappedArcs.Arcs := prodBitEncoding Tape Tape
abbrev Input_degreeTwoWrappedArcs := prodBitEncoding Args_degreeTwoWrappedArcs Names
abbrev Output_degreeTwoWrappedArcs := prodBitEncoding N_degreeTwoWrappedArcs (prodBitEncoding Open Arcs)

/-- The input of the wrapped arc reader. -/
abbrev DegreeTwoWrappedArcsInput :=
  (FieldedCheckerboardStep × (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction))) ×
      List ℕ

/-- The output of the wrapped arc reader. -/
abbrev DegreeTwoWrappedArcsOutput := ℕ × (ProjectedCornerPairOpenOutput ×
    (List ProjectedHostToken × List ProjectedHostToken))

/-- The bit encoding of `DegreeTwoWrappedArcsInput`. -/
abbrev degreeTwoWrappedArcsInputBits : BitEncoding DegreeTwoWrappedArcsInput := Input_degreeTwoWrappedArcs
/-- The bit encoding of `DegreeTwoWrappedArcsOutput`. -/
abbrev degreeTwoWrappedArcsOutputBits : BitEncoding DegreeTwoWrappedArcsOutput := Output_degreeTwoWrappedArcs

abbrev Marks_degreeTwoWrappedArcs := prodBitEncoding Mark_degreeTwoWrappedArcs Mark_degreeTwoWrappedArcs
abbrev DegreeTwoWrappedArcs.Selection := prodBitEncoding (prodBitEncoding Marks_degreeTwoWrappedArcs Banks) Names

/-- Open both controls on the live row selected by the second
original mark, then read the two cyclic arcs of the result. -/
def projectedLiveWrappedArcsProgram :
    Program (((LiveHostProjectorMark × LiveHostProjectorMark) ×
      (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction))) × List ℕ)
      (Option DegreeTwoWrappedArcsOutput) Selection (optionBitEncoding Output_degreeTwoWrappedArcs) := by
  let args := projectFirst (prodBitEncoding Marks_degreeTwoWrappedArcs Banks) Names
  let marks := (projectFirst Marks_degreeTwoWrappedArcs Banks).comp args
  let banks := (projectSecond Marks_degreeTwoWrappedArcs Banks).comp args
  let registry := projectSecond (prodBitEncoding Marks_degreeTwoWrappedArcs Banks) Names
  let index := projectedLiveHostIndexProgram.comp (banks.fanout ((projectSecond Mark_degreeTwoWrappedArcs Mark_degreeTwoWrappedArcs).comp marks))
  let tape := (selectFramedListGetD Tape []).comp (index.fanout (projectedLiveHostTapesProgram.comp banks))
  let opened := projectedCornerPairOpenProgram.comp (marks.fanout (tape.fanout registry))
  let payload := (optionGetD Open ([],[],[],[])).comp opened
  let visits := listBitEncoding (prodBitEncoding N_degreeTwoWrappedArcs N_degreeTwoWrappedArcs)
  let host := (projectFirst Tape (prodBitEncoding visits visits)).comp
    ((projectSecond Names (prodBitEncoding Tape (prodBitEncoding visits visits))).comp payload)
  let arcs := projectedBareArcsProgram.comp (marks.fanout host)
  let result := (optionSome Output_degreeTwoWrappedArcs).comp (index.fanout (payload.fanout ((optionGetD Arcs ([],[])).comp arcs)))
  let both := (ofFiniteDomain (prodBitEncoding boolBitEncoding boolBitEncoding) boolBitEncoding
    (fun p => p.1 && p.2)).comp (((optionIsSome Open).comp opened).fanout ((optionIsSome Arcs).comp arcs))
  exact (selectByBool (optionBitEncoding Output_degreeTwoWrappedArcs)).comp (both.fanout (result.fanout
    (constant Selection (optionBitEncoding Output_degreeTwoWrappedArcs) none)))

attribute [local irreducible] projectedLiveHostIndexProgram projectedLiveHostTapesProgram
  projectedCornerPairOpenProgram projectedBareArcsProgram

attribute [local irreducible] projectedLiveWrappedArcsProgram

/-- Read the M2 arcs with its numbered retained and retired flags. -/
def degreeTwoWrappedArcsProgram : Program DegreeTwoWrappedArcsInput (Option DegreeTwoWrappedArcsOutput)
    Input_degreeTwoWrappedArcs (optionBitEncoding Output_degreeTwoWrappedArcs) :=
  let args := projectFirst Args_degreeTwoWrappedArcs Names
  let step := (projectFirst Step Banks).comp args
  let banks := (projectSecond Step Banks).comp args
  let keep := originalProjectedHostMarkProgram.comp (degreeTwoStepFollowingHostProgram.comp step)
  let remove := originalProjectedHostMarkProgram.comp (degreeTwoStepAnchorProgram.comp step)
  projectedLiveWrappedArcsProgram.comp (((keep.fanout remove).fanout banks).fanout (projectSecond Args_degreeTwoWrappedArcs Names))

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev CutInput := FieldedEvenEdgefulInput R
private abbrev source (x : CutInput R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : CutInput R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoWrappedArcsProgram degreeTwoProjectedLiveSelectProgram

end SymPlGH.Record
