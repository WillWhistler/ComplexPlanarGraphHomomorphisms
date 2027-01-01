module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedStepChosenLabel
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedList

/-!
# One costed label printer for a complete routed table list

Each step prepends its direct route labels and appends its reciprocal
route, crossing, and inverse-curl labels. Therefore a whole schedule
can be printed with framed map, reverse, flatten, and append, without
an iterated client whose output size needs a separate cap.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- Labels appended after the current chosen operator by one physical
routed shrinking step. -/
noncomputable def FixedActualCSPRoutingResources.routedTailLabelWordsProgram
    (R : FixedActualCSPRoutingResources palette L) :
    Program FinitePermutationTable (List (List Bool))
      finitePermutationTableBitEncoding
      (listBitEncoding bitstringEncoding) := by
  let T := finitePermutationTableBitEncoding
  let W := listBitEncoding bitstringEncoding
  let inverse := R.inverseRouteLabelWordsProgram
  let crossing : Program _ _ T W :=
    constant T W R.chosenCrossing.labelWords
  let curl : Program _ _ T W :=
    constant T W R.chosenInverseCurl.labelWords
  let first := (appendFramedList bitstringEncoding).comp
    (inverse.fanout crossing)
  exact (appendFramedList bitstringEncoding).comp
    (first.fanout curl)

/-- The tail label words are the inverse route label words followed by the chosen crossing words. -/
@[simp] theorem FixedActualCSPRoutingResources.routedTailLabelWordsProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (table : FinitePermutationTable) :
    R.routedTailLabelWordsProgram.run table =
      R.inverseRouteLabelWordsProgram.run table ++
        R.chosenCrossing.labelWords ++
        R.chosenInverseCurl.labelWords := by
  simp [routedTailLabelWordsProgram]

/-- One standard-TM2 label printer for the entire physical shrinking
transcript. The initial chosen label row and every route table are
source-paid; fixed local label blocks are compiled constants. -/
noncomputable def FixedActualCSPRoutingResources.routedScheduleLabelWordsProgram
    (R : FixedActualCSPRoutingResources palette L) :
    Program (List (List Bool) × List FinitePermutationTable)
      (List (List Bool))
      (prodBitEncoding (listBitEncoding bitstringEncoding)
        (listBitEncoding finitePermutationTableBitEncoding))
      (listBitEncoding bitstringEncoding) := by
  let W := listBitEncoding bitstringEncoding
  let T := finitePermutationTableBitEncoding
  let LT := listBitEncoding T
  let Input := prodBitEncoding W LT
  let initial : Program _ _ Input W := projectFirst W LT
  let tables : Program _ _ Input LT := projectSecond W LT
  let directRows := (mapFramedList R.directRouteLabelWordsProgram).comp
    tables
  let reversed := (reverseFramedList W).comp directRows
  let directFlat := (flattenFramedList bitstringEncoding).comp
    reversed
  let tailRows := (mapFramedList R.routedTailLabelWordsProgram).comp
    tables
  let tailFlat := (flattenFramedList bitstringEncoding).comp
    tailRows
  let first := (appendFramedList bitstringEncoding).comp
    (directFlat.fanout initial)
  exact (appendFramedList bitstringEncoding).comp
    (first.fanout tailFlat)

/-- Exact semantic row of the costed whole-schedule printer. -/
theorem FixedActualCSPRoutingResources.routedScheduleLabelWordsProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (initial : List (List Bool))
    (tables : List FinitePermutationTable) :
    R.routedScheduleLabelWordsProgram.run (initial, tables) =
      ((tables.map R.directRouteLabelWordsProgram.run).reverse.flatten ++
        initial) ++
        (tables.map R.routedTailLabelWordsProgram.run).flatten := by
  simp only [routedScheduleLabelWordsProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, reverseFramedList_run,
    flattenFramedList_run, appendFramedList_run]

/-- The framed map/flatten printer is exactly the ordinary sequential
update of the same physical label rows. -/
theorem FixedActualCSPRoutingResources.routedStepLabelFold_eq_scheduleWords
    (R : FixedActualCSPRoutingResources palette L)
    (initial : List (List Bool))
    (tables : List FinitePermutationTable) :
    stateAfter R.routedStepLabelWordsProgram.run initial tables =
      R.routedScheduleLabelWordsProgram.run (initial, tables) := by
  rw [R.routedScheduleLabelWordsProgram_run]
  induction tables generalizing initial with
  | nil =>
      simp [stateAfter]
  | cons table rest ih =>
      simp only [stateAfter, List.foldl_cons,
        List.map_cons, List.reverse_cons,
        List.flatten_cons]
      change stateAfter R.routedStepLabelWordsProgram.run
        (R.routedStepLabelWordsProgram.run (initial, table)) rest = _
      rw [ih]
      rw [R.routedStepLabelWordsProgram_run,
        R.routedTailLabelWordsProgram_run]
      simp only [List.flatten_cons, List.flatten_append]
      simp only [List.append_assoc, List.flatten_nil,
        List.nil_append]

end SymPlGH.Bridge
