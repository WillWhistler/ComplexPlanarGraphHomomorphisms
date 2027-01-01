module

public import SymPlGH.Problem.Degree.DegreeTwoCyclicArchiveRebind
public import SymPlGH.Problem.Degree.DegreeTwoProjectedLiveRow
public import SymPlGH.Problem.Projected.ProjectedDegreeTwoProductFork
public import SymPlGH.Problem.Degree.DegreeTwoProjectedWrite
public import SymPlGH.Problem.Chronological.ChronologicalFoldedWhiteLeaf
public import SymPlGH.Problem.Projected.ProjectedArchiveCornerProgram
public import SymPlGH.Problem.Projected.ProjectedLiveHostSelect
public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRoster
public import SymPlGH.Problem.Live.LiveHostReferenceCensus
public import SymPlGH.Problem.OpenFoldedProjectedFace

/-!
# Install the saved fold at the surviving host exit

The new passage refers to the host word Y and the original
ordered cut flags. The live projected row uses that passage once
and retains the exterior in its measured inverse order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_openFoldedProjectedSuccessor := natBitEncoding
abbrev B_openFoldedProjectedSuccessor := boolBitEncoding
abbrev OpenFoldedProjectedSuccessor.Names := listBitEncoding N_openFoldedProjectedSuccessor
open OpenFoldedProjectedSuccessor
abbrev OpenFoldedProjectedSuccessor.Step := fieldedCheckerboardStepBits
abbrev OpenFoldedProjectedSuccessor.SlotRest := prodBitEncoding N_openFoldedProjectedSuccessor (prodBitEncoding N_openFoldedProjectedSuccessor B_openFoldedProjectedSuccessor)
abbrev OpenFoldedProjectedSuccessor.Token := projectedHostTokenBits
abbrev OpenFoldedProjectedSuccessor.Tape := listBitEncoding Token
abbrev OpenFoldedProjectedSuccessor.Inst := projectedHostLocalInstructionBits
abbrev Row_openFoldedProjectedSuccessor := listBitEncoding Inst
abbrev Rows_openFoldedProjectedSuccessor := listBitEncoding Row_openFoldedProjectedSuccessor
abbrev OpenFoldedProjectedSuccessor.Owner := prodBitEncoding N_openFoldedProjectedSuccessor N_openFoldedProjectedSuccessor
abbrev OpenFoldedProjectedSuccessor.Plan := prodBitEncoding N_openFoldedProjectedSuccessor (prodBitEncoding Owner Tape)
abbrev Context_openFoldedProjectedSuccessor := prodBitEncoding Step Plan
abbrev OpenFoldedProjectedSuccessor.Banks := prodBitEncoding boundHostStateBits Rows_openFoldedProjectedSuccessor
abbrev Request_openFoldedProjectedSuccessor := prodBitEncoding Context_openFoldedProjectedSuccessor Banks

/-- The input of the projected successor step: the fielded step, the saved fold with its projected
    host tokens, and the bound host state. -/
abbrev FoldedWhiteProjectedSuccessorInput :=
  (FieldedCheckerboardStep × (ℕ × ((ℕ × ℕ) × List ProjectedHostToken))) ×
    (BoundHostState × List (List ProjectedHostLocalInstruction))

/-- Install the exact saved host handle and update its selected
projected row on the same original exit. -/
def foldedWhiteProjectedSuccessorProgram :
    Program FoldedWhiteProjectedSuccessorInput
      (BoundHostState × List (List ProjectedHostLocalInstruction)) Request_openFoldedProjectedSuccessor Banks := by
  let request := projectFirst Context_openFoldedProjectedSuccessor Banks
  let old := projectSecond Context_openFoldedProjectedSuccessor Banks
  let step := (projectFirst Step Plan).comp request
  let info := (projectSecond Step Plan).comp request
  let index := (projectFirst N_openFoldedProjectedSuccessor (prodBitEncoding Owner Tape)).comp info
  let packet := (projectSecond N_openFoldedProjectedSuccessor (prodBitEncoding Owner Tape)).comp info
  let owner := (projectFirst Owner Tape).comp packet
  let flags := foldedWhiteStepSlotsProgram.comp step
  let entry := (projectFirst N_openFoldedProjectedSuccessor SlotRest).comp flags
  let exit := (projectFirst N_openFoldedProjectedSuccessor B_openFoldedProjectedSuccessor).comp
    ((projectSecond N_openFoldedProjectedSuccessor (prodBitEncoding N_openFoldedProjectedSuccessor B_openFoldedProjectedSuccessor)).comp ((projectSecond N_openFoldedProjectedSuccessor SlotRest).comp flags))
  let binding := owner.fanout ((constant Request_openFoldedProjectedSuccessor B_openFoldedProjectedSuccessor true).fanout (exit.fanout entry))
  let hosts := degreeTwoCyclicArchiveRebindProgram.comp (((projectFirst boundHostStateBits Rows_openFoldedProjectedSuccessor).comp old).fanout
    (index.fanout (binding.fanout (constant Request_openFoldedProjectedSuccessor Names []))))
  let exterior := (mapFramedList (sumInl Token N_openFoldedProjectedSuccessor)).comp ((projectSecond Owner Tape).comp packet)
  let kept := (originalProjectedHostMarkProgram.comp exit).fanout (constant Request_openFoldedProjectedSuccessor (listBitEncoding unitBitEncoding)
      [])
  let around := ((constant Request_openFoldedProjectedSuccessor Rows_openFoldedProjectedSuccessor []).fanout ((singletonFramedList Row_openFoldedProjectedSuccessor).comp exterior)).fanout
    (constant Request_openFoldedProjectedSuccessor (prodBitEncoding Row_openFoldedProjectedSuccessor Row_openFoldedProjectedSuccessor) ([],[]))
  let row := degreeTwoProjectedLiveRowProgram.comp ((index.fanout ((projectFirst N_openFoldedProjectedSuccessor N_openFoldedProjectedSuccessor).comp owner)).fanout
      (kept.fanout around))
  exact hosts.fanout ((setFramedList Row_openFoldedProjectedSuccessor).comp (row.fanout ((projectSecond boundHostStateBits Rows_openFoldedProjectedSuccessor).comp old)))

attribute [local irreducible] foldedWhiteStepSlotsProgram degreeTwoProjectedLiveRowProgram
  degreeTwoCyclicArchiveRebindProgram

open SymPlGH.Source.MapCode SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev GraphInput := FieldedEvenEdgefulInput R
private abbrev source (x : GraphInput R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : GraphInput R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
