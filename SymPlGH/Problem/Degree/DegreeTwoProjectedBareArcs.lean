module

public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedArcTapes
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedTrace
public import SymPlGH.Problem.Degree.DegreeTwoProjectedLiveSelect
public import SymPlGH.Problem.Initial.InitialBoundHostContours
public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRoster

/-!
# Cut the original cyclic product at the numbered degree-two controls

When the two endpoint projectors are bare factors, read the
interval in inverse-face order even across the stored head.
The first arc carries the original centre. The other arc
keeps the surviving exterior factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.CopyPartition Matrix

abbrev N_degreeTwoProjectedBareArcs := natBitEncoding
abbrev DegreeTwoProjectedBareArcs.Step := fieldedCheckerboardStepBits
open DegreeTwoProjectedBareArcs
abbrev DegreeTwoProjectedBareArcs.Tape := listBitEncoding projectedHostTokenBits
abbrev Pair_degreeTwoProjectedBareArcs := prodBitEncoding Tape Tape
abbrev DegreeTwoProjectedBareArcs.Factors := listBitEncoding Tape
abbrev Row_degreeTwoProjectedBareArcs := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_degreeTwoProjectedBareArcs := listBitEncoding Row_degreeTwoProjectedBareArcs
abbrev DegreeTwoProjectedBareArcs.Banks := prodBitEncoding Rows_degreeTwoProjectedBareArcs Rows_degreeTwoProjectedBareArcs

abbrev Marks_degreeTwoProjectedBareArcs := prodBitEncoding liveHostProjectorMarkBits liveHostProjectorMarkBits

/-- Cut the resolved factor list at two bare original controls.
The result retains both whole arcs in cyclic order. -/
def projectedBareArcsProgram :
    Program ((LiveHostProjectorMark × LiveHostProjectorMark) × List ProjectedHostToken)
      (Option (List ProjectedHostToken × List ProjectedHostToken))
      (prodBitEncoding Marks_degreeTwoProjectedBareArcs Tape) (optionBitEncoding Pair_degreeTwoProjectedBareArcs) :=
  let factors := projectedHostFactorTapesProgram.comp (projectSecond Marks_degreeTwoProjectedBareArcs Tape)
  let opened := projectedCyclicFactorListsProgram.comp ((projectFirst Marks_degreeTwoProjectedBareArcs Tape).fanout factors)
  let write := (projectedProductTapeProgram.comp (projectFirst Factors Factors)).fanout
    (projectedProductTapeProgram.comp (projectSecond Factors Factors))
  (mapOptionProgram write ([],[])).comp opened

/-- Read the two arcs at the actual numbered degree-two controls. -/
def degreeTwoProjectedBareArcsProgram :
    Program (FieldedCheckerboardStep × List ProjectedHostToken)
      (Option (List ProjectedHostToken × List ProjectedHostToken))
      (prodBitEncoding Step Tape) (optionBitEncoding Pair_degreeTwoProjectedBareArcs) :=
  let step := projectFirst Step Tape
  let keep := originalProjectedHostMarkProgram.comp (degreeTwoStepFollowingHostProgram.comp step)
  let remove := originalProjectedHostMarkProgram.comp (degreeTwoStepAnchorProgram.comp step)
  projectedBareArcsProgram.comp ((keep.fanout remove).fanout (projectSecond Step Tape))

/-- Read both arcs of the same live host found by the numbered
degree-two selector. The output retains its original live index. -/
def degreeTwoSelectedProjectedBareArcsProgram :
    Program (FieldedCheckerboardStep × (List (List ProjectedHostLocalInstruction) ×
        List (List ProjectedHostLocalInstruction)))
      (ℕ × Option (List ProjectedHostToken × List ProjectedHostToken))
      (prodBitEncoding Step Banks) (prodBitEncoding N_degreeTwoProjectedBareArcs (optionBitEncoding Pair_degreeTwoProjectedBareArcs)) :=
  let owner := (projectFirst N_degreeTwoProjectedBareArcs _).comp degreeTwoProjectedLiveSelectProgram
  let tapes := projectedLiveHostTapesProgram.comp (projectSecond Step Banks)
  let selected := (selectFramedListGetD Tape []).comp (owner.fanout tapes)
  owner.fanout (degreeTwoProjectedBareArcsProgram.comp ((projectFirst Step Banks).fanout selected))

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoSelectedProjectedBareArcsProgram degreeTwoProjectedBareArcsProgram degreeTwoProjectedLiveSelectProgram

end SymPlGH.Record
