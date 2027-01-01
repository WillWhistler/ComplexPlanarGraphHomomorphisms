module

public import SymPlGH.Problem.Numbered.NumberedWhiteBigonOpenTrace
public import SymPlGH.Problem.Swept.SweptChordPhysicalGate
public import SymPlGH.Problem.RoundDiskChord
public import PlanarHom.CirclePoleChart
public import SymPlGH.Problem.Swept.SweptGateExteriorCorridor
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.Swept.SweptCrossingRoster
public import SymPlGH.Problem.RoundRimTraversal
public import SymPlGH.Problem.RoundLegCrossing
public import SymPlGH.Problem.Swept.SweptProperArcPhysicalGate
public import SymPlGH.Problem.ProperDiskArcIsotopy
public import SymPlGH.Problem.ProperArcFamilyIsotopy
public import SymPlGH.Problem.RelativeEvacuationLegs
public import SymPlGH.Problem.Measured.MeasuredEndSeamComplement
public import PlanarHom.RadialPottsAssemblyRibbonMiddle
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.RoundRimArcCoordinates
public import SymPlGH.Problem.RoundRimRecut
public import SymPlGH.Problem.RoundRimRows
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport
public import Mathlib.Order.Fin.Basic
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Cut the original host row at its measured gap addresses

Every gap is read from the retained row. Consecutive equal gaps
leave an empty interval, with the strip itself still present.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {Slot : Type} (slotBits : BitEncoding Slot)

abbrev N_whiteBigonHostIntervalProgram := natBitEncoding
abbrev Marks_whiteBigonHostIntervalProgram := listBitEncoding N_whiteBigonHostIntervalProgram
abbrev WhiteBigonHostIntervalProgram.Locations := prodBitEncoding N_whiteBigonHostIntervalProgram N_whiteBigonHostIntervalProgram
open WhiteBigonHostIntervalProgram
local notation "Word" => listBitEncoding slotBits
local notation "Input" => prodBitEncoding Word Marks_whiteBigonHostIntervalProgram
local notation "Read" => prodBitEncoding Input Locations

def whiteBigonHostIntervalAtProgram :
    Program ((List Slot × List ℕ) × (ℕ × ℕ)) (List Slot) Read Word := by
  let source := projectFirst Input Locations
  let index := (projectFirst N_whiteBigonHostIntervalProgram N_whiteBigonHostIntervalProgram).comp (projectSecond Input Locations)
  let high := (projectSecond N_whiteBigonHostIntervalProgram N_whiteBigonHostIntervalProgram).comp (projectSecond Input Locations)
  let lows := (projectSecond Word Marks_whiteBigonHostIntervalProgram).comp source
  let low := (selectFramedListGetD N_whiteBigonHostIntervalProgram 0).comp (index.fanout lows)
  let word := (projectFirst Word Marks_whiteBigonHostIntervalProgram).comp source
  let width := subtract.comp (high.fanout low)
  let rest := (dropVariableFramedList slotBits).comp (low.fanout word)
  exact (takeFramedList slotBits).comp (width.fanout rest)

/-- Write all consecutive intervals, preserving the original order
inside each one. The old endpoints add the two exterior cut bounds. -/
def whiteBigonHostIntervalsProgram :
    Program (List Slot × List ℕ) (List (List Slot)) Input (listBitEncoding Word) := by
  let word := projectFirst Word Marks_whiteBigonHostIntervalProgram
  let gaps := projectSecond Word Marks_whiteBigonHostIntervalProgram
  let zero := constant Input Marks_whiteBigonHostIntervalProgram [0]
  let lows := (appendFramedList N_whiteBigonHostIntervalProgram).comp (zero.fanout gaps)
  let declared := (singletonFramedList N_whiteBigonHostIntervalProgram).comp ((lengthFramedList slotBits).comp word)
  let highs := (appendFramedList N_whiteBigonHostIntervalProgram).comp (gaps.fanout declared)
  exact (indexedRetainedWordRow (whiteBigonHostIntervalAtProgram slotBits)).comp ((word.fanout lows).fanout highs)

end SymPlGH.Record
