module

public import SymPlGH.Problem.BlackBigon.BlackBigonRootGrafts
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedMarks
public import SymPlGH.Problem.Degree.DegreeTwoPhysicalVisits
public import SymPlGH.Problem.DecoratedRootSplice
public import SymPlGH.Problem.Fielded.FieldedRootRosterReplay
public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootReplay
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoFanLedger

/-!
# Read the remaining COPY fan at the original wrapped flag

The marked slot anchors the cyclic order before retirement.
The same printed edit keeps or replaces each other slot before
the old word visits the physical arms of the root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

abbrev N_blackBigonOneStripFanRead := natBitEncoding
abbrev Mark_blackBigonOneStripFanRead := liveHostProjectorMarkBits
abbrev BlackBigonOneStripFanRead.Slot := physicalRootPortBits
open BlackBigonOneStripFanRead
abbrev Row_blackBigonOneStripFanRead := listBitEncoding Slot
abbrev BlackBigonOneStripFanRead.Contour := prodBitEncoding Mark_blackBigonOneStripFanRead rootRosterBits
abbrev BlackBigonOneStripFanRead.Step := fieldedCheckerboardStepBits
abbrev BlackBigonOneStripFanRead.Clock := prodBitEncoding Step N_blackBigonOneStripFanRead
abbrev Input_blackBigonOneStripFanRead := prodBitEncoding Contour Clock

/-- The input of the one-strip fan read. -/
abbrev BlackBigonOneStripFanInput := (LiveHostProjectorMark × RootRoster) × (FieldedCheckerboardStep × ℕ)

/-- Read the surviving physical arms after the actual marked
root slot, in its original cyclic order. -/
def blackBigonOneStripFanProgram : Program BlackBigonOneStripFanInput (List DecoratedRootSlot) Input_blackBigonOneStripFanRead Row_blackBigonOneStripFanRead := by
  let contour := projectFirst Contour Clock
  let mark := (projectFirst Mark_blackBigonOneStripFanRead rootRosterBits).comp contour
  let roots := (projectSecond Mark_blackBigonOneStripFanRead rootRosterBits).comp contour
  let flag := (constant Input_blackBigonOneStripFanRead boolBitEncoding false).fanout ((projectSecond boolBitEncoding N_blackBigonOneStripFanRead).comp mark)
  let word := (rootWordContainingPortProgram Slot).comp (flag.fanout roots)
  let visits := (degreeTwoPhysicalVisitsProgram Slot).comp (word.fanout flag)
  let clock := projectSecond Contour Clock
  let step := (projectFirst Step N_blackBigonOneStripFanRead).comp clock
  let grafts := blackBigonStepGraftsProgram.comp clock
  let edit := bigonStepRootRosterProgram.comp ((step.fanout grafts).fanout ((singletonFramedList Row_blackBigonOneStripFanRead).comp visits))
  let final := (selectFramedListGetD Row_blackBigonOneStripFanRead []).comp ((constant Input_blackBigonOneStripFanRead N_blackBigonOneStripFanRead 0).fanout edit)
  let turnRows := listBitEncoding physicalCornerTurnRowBits
  let state := prodBitEncoding numericCheckerboardScheduleStateBits turnRows
  let move := prodBitEncoding (optionBitEncoding
      numericCheckerboardPhysicalMoveBits) numericCheckerboardScheduleStateBits
  let turns := (projectSecond numericCheckerboardScheduleStateBits turnRows).comp ((projectFirst state move).comp step)
  let black := (mapFramedList (projectFirst N_blackBigonOneStripFanRead (prodBitEncoding N_blackBigonOneStripFanRead N_blackBigonOneStripFanRead))).comp turns
  exact physicalVisitsOfRootContourProgram.comp (black.fanout final)

attribute [local irreducible] rootWordContainingPortProgram degreeTwoPhysicalVisitsProgram
  bigonStepRootRosterProgram physicalVisitsOfRootContourProgram

set_option maxRecDepth 1600 in
/-- The one-strip fan program finds the root loop through the mark's flag, edits the roster by the
    step's grafts, and returns the physical visits of the edited root contour. -/
theorem blackBigonOneStripFanProgram_run (mark : LiveHostProjectorMark) (roots : RootRoster)
    (step : FieldedCheckerboardStep) (next : ℕ) :
    let flag : DecoratedRootSlot := (false,mark.2)
    let loop := (rootWordContainingPortProgram Slot).run (flag,roots)
    let visits := (degreeTwoPhysicalVisitsProgram Slot).run (loop,flag)
    let edit := bigonStepRootRosterProgram.run ((step,blackBigonStepGraftsProgram.run (step,next)),[visits])
    blackBigonOneStripFanProgram.run ((mark,roots),step,next) =
      physicalVisitsOfRootContourProgram.run (step.1.2.map Prod.fst,edit[0]?.getD []) := by
  simp only [blackBigonOneStripFanProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    constant_run,singletonFramedList_run,selectFramedListGetD_run,mapFramedList_run]
  rfl

section Payments

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "PaymentBits" => scalarLedgerBits G k

end Payments

end SymPlGH.Record
