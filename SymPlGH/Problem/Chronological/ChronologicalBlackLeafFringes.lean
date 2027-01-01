module

public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafSelection
public import SymPlGH.Problem.DecoratedRootSplice

/-!
# Read the original fringes of the black-leaf tip

Open the tip's old word at its retiring original black port.
The old fringe visits preserve the order of this opening. The
two deleted core flags are omitted from the closed root word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted SymPlGH.Complexity.Structured

abbrev N_chronologicalBlackLeafFringes := natBitEncoding
private abbrev Roots := listBitEncoding N_chronologicalBlackLeafFringes
abbrev ChronologicalBlackLeafFringes.Slot := physicalRootPortBits
open ChronologicalBlackLeafFringes
abbrev Word_chronologicalBlackLeafFringes := listBitEncoding Slot
abbrev Words_chronologicalBlackLeafFringes := listBitEncoding Word_chronologicalBlackLeafFringes
abbrev ChronologicalBlackLeafFringes.Step := fieldedCheckerboardStepBits
abbrev ChronologicalBlackLeafFringes.Frame := FieldedCheckerboardStep × List (List DecoratedRootSlot)
abbrev ChronologicalBlackLeafFringes.FrameBits := prodBitEncoding Step Words_chronologicalBlackLeafFringes

attribute [local irreducible] blackLeafStepRootsProgram

/-- Visit the old tip word once in the order based at the
original black corner. Each returned entry was already a
physical fringe of the original root. -/
def blackLeafStepOldFringesProgram : Program Frame (List DecoratedRootSlot) FrameBits Word_chronologicalBlackLeafFringes := by
  let roots := blackLeafStepRootsProgram.comp (projectFirst Step Words_chronologicalBlackLeafFringes)
  let words := projectSecond Step Words_chronologicalBlackLeafFringes
  let root := (selectFramedListGetD N_chronologicalBlackLeafFringes 0).comp ((constant FrameBits N_chronologicalBlackLeafFringes 0).fanout roots)
  let flag := (constant FrameBits boolBitEncoding false).fanout root
  let full := (rootWordContainingPortProgram Slot).comp (flag.fanout words)
  let opened := (degreeTwoPhysicalVisitsProgram Slot).comp (full.fanout flag)
  let fringe := (projectFirst boolBitEncoding N_chronologicalBlackLeafFringes).comp (projectSecond FrameBits Slot)
  let kept := retainedFramedFilter FrameBits Slot opened fringe
  let visits := (lengthFramedList N_chronologicalBlackLeafFringes).comp roots
  let present := lessThan.comp ((constant FrameBits N_chronologicalBlackLeafFringes 0).fanout visits)
  exact (selectByBool Word_chronologicalBlackLeafFringes).comp (present.fanout (kept.fanout (constant FrameBits Word_chronologicalBlackLeafFringes [])))

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
