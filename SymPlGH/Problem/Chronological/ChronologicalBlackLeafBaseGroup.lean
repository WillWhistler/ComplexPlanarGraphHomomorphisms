module

public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafRootSuccessor
public import SymPlGH.Problem.BlackLeaf.BlackLeafBaseRoster
public import SymPlGH.Problem.Cyclic.CyclicOpenedLeafSlots

/-!
# Store the selected grouped host at the surviving base

The original black port determines the shore of the new fringe.
Append its saved grouped word address to the binding list and
install the new occurrence at that same port. The root writer
removes the detached tip separately.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation
open SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

abbrev N_chronologicalBlackLeafBaseGroup := natBitEncoding
abbrev Pair_chronologicalBlackLeafBaseGroup := prodBitEncoding N_chronologicalBlackLeafBaseGroup N_chronologicalBlackLeafBaseGroup
abbrev ChronologicalBlackLeafBaseGroup.Names := listBitEncoding N_chronologicalBlackLeafBaseGroup
open ChronologicalBlackLeafBaseGroup
abbrev Rows_chronologicalBlackLeafBaseGroup := listBitEncoding (listBitEncoding physicalRootPortBits)
abbrev Step_chronologicalBlackLeafBaseGroup := fieldedCheckerboardStepBits
abbrev ChronologicalBlackLeafBaseGroup.InputBits := prodBitEncoding (prodBitEncoding Step_chronologicalBlackLeafBaseGroup Pair_chronologicalBlackLeafBaseGroup) (prodBitEncoding Names Rows_chronologicalBlackLeafBaseGroup)
abbrev ChronologicalBlackLeafBaseGroup.OutputBits := prodBitEncoding Names Rows_chronologicalBlackLeafBaseGroup

/-- The input of the base group store. -/
abbrev BlackLeafBaseGroupInput :=
  (FieldedCheckerboardStep × (ℕ × ℕ)) × (List ℕ × List (List DecoratedRootSlot))

attribute [local irreducible] blackLeafStepRootRosterProgram blackLeafStepBasePortsProgram

/-- Install the paid group of the surviving shore at the original
base, using the next free fringe address and the original word table. -/
def blackLeafBaseGroupProgram :
    Program BlackLeafBaseGroupInput (List ℕ × List (List DecoratedRootSlot)) InputBits OutputBits := by
  let controls := projectFirst (prodBitEncoding Step_chronologicalBlackLeafBaseGroup Pair_chronologicalBlackLeafBaseGroup) OutputBits
  let old := projectSecond (prodBitEncoding Step_chronologicalBlackLeafBaseGroup Pair_chronologicalBlackLeafBaseGroup) OutputBits
  let step := (projectFirst Step_chronologicalBlackLeafBaseGroup Pair_chronologicalBlackLeafBaseGroup).comp controls
  let groups := (projectSecond Step_chronologicalBlackLeafBaseGroup Pair_chronologicalBlackLeafBaseGroup).comp controls
  let ports := (projectSecond N_chronologicalBlackLeafBaseGroup Pair_chronologicalBlackLeafBaseGroup).comp (blackLeafStepBasePortsProgram.comp step)
  let black := (projectSecond N_chronologicalBlackLeafBaseGroup N_chronologicalBlackLeafBaseGroup).comp ports
  let shore := (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp (parity.comp black)
  let left := (projectFirst N_chronologicalBlackLeafBaseGroup N_chronologicalBlackLeafBaseGroup).comp groups
  let right := (projectSecond N_chronologicalBlackLeafBaseGroup N_chronologicalBlackLeafBaseGroup).comp groups
  let selected := (selectByBool N_chronologicalBlackLeafBaseGroup).comp (shore.fanout (right.fanout left))
  let directory := (projectFirst Names Rows_chronologicalBlackLeafBaseGroup).comp old
  let words := (projectSecond Names Rows_chronologicalBlackLeafBaseGroup).comp old
  let fresh := (lengthFramedList N_chronologicalBlackLeafBaseGroup).comp directory
  let bindings := (appendFramedList N_chronologicalBlackLeafBaseGroup).comp (directory.fanout ((singletonFramedList N_chronologicalBlackLeafBaseGroup).comp selected))
  let roots := blackLeafStepRootRosterProgram.comp (step.fanout (fresh.fanout words))
  exact bindings.fanout roots

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram blackLeafBaseGroupProgram

end SymPlGH.Record
