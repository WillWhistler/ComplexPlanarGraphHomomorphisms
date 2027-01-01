module

public import SymPlGH.Problem.Degree.DegreeTwoProjectedHostReads
public import SymPlGH.Problem.Projected.ProjectedLiveHostSelect

/-!
# Select the live host for the numbered degree-two cut

The incoming original flag determines the live row. Read all
three controls from that row in the exact numbered cut order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted Equiv.Perm

abbrev N_degreeTwoProjectedLiveSelect := natBitEncoding
abbrev Mark_degreeTwoProjectedLiveSelect := liveHostProjectorMarkBits
abbrev DegreeTwoProjectedLiveSelect.Step := fieldedCheckerboardStepBits
open DegreeTwoProjectedLiveSelect
abbrev Row_degreeTwoProjectedLiveSelect := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_degreeTwoProjectedLiveSelect := listBitEncoding Row_degreeTwoProjectedLiveSelect
abbrev DegreeTwoProjectedLiveSelect.Banks := prodBitEncoding Rows_degreeTwoProjectedLiveSelect Rows_degreeTwoProjectedLiveSelect
abbrev Input_degreeTwoProjectedLiveSelect := prodBitEncoding Step Banks
abbrev DegreeTwoProjectedLiveSelect.Tape := listBitEncoding projectedHostTokenBits
abbrev DegreeTwoProjectedLiveSelect.Read := prodBitEncoding projectedHostCornerReadBits (listBitEncoding Tape)
abbrev Controls_degreeTwoProjectedLiveSelect := listBitEncoding (prodBitEncoding Mark_degreeTwoProjectedLiveSelect (optionBitEncoding Read))

/-- Read the host index from the same printed flag used by the
degree-two controls, then reopen the whole selected host. -/
def degreeTwoProjectedLiveSelectProgram :
    Program (FieldedCheckerboardStep × (List (List ProjectedHostLocalInstruction) ×
        List (List ProjectedHostLocalInstruction)))
      (ℕ × List DegreeTwoProjectedControlRead) Input_degreeTwoProjectedLiveSelect (prodBitEncoding N_degreeTwoProjectedLiveSelect Controls_degreeTwoProjectedLiveSelect) :=
  let step := projectFirst Step Banks
  let banks := projectSecond Step Banks
  let marks := degreeTwoProjectedControlMarksProgram.comp step
  let key := (selectFramedListGetD Mark_degreeTwoProjectedLiveSelect (false,0)).comp ((constant Input_degreeTwoProjectedLiveSelect N_degreeTwoProjectedLiveSelect 0).fanout marks)
  let owner := projectedLiveHostIndexProgram.comp (banks.fanout key)
  let saved := (projectFirst Rows_degreeTwoProjectedLiveSelect Rows_degreeTwoProjectedLiveSelect).comp banks
  let live := (projectSecond Rows_degreeTwoProjectedLiveSelect Rows_degreeTwoProjectedLiveSelect).comp banks
  let selected := (selectFramedListGetD Row_degreeTwoProjectedLiveSelect []).comp (owner.fanout live)
  owner.fanout (degreeTwoProjectedHostReadsProgram.comp (step.fanout (saved.fanout selected)))

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev CutInput := FieldedEvenEdgefulInput R
private abbrev source (x : CutInput R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : CutInput R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoProjectedLiveSelectProgram

end SymPlGH.Record
