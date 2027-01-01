module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedRouteLabelProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedInverseCurlLabel
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid label rows for one physical routed step

The direct crossing route, current actual operator, reciprocal route,
last-pair crossing, and inverse curl appear in that physical order.
Each finite table determines the two route label blocks; the current
chosen label row is an explicit input. The terminal same-width route
uses only the first three blocks.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- Print the full chosen palette-label row for one routed-and-shrunk
step from the previous row and the complete finite route table. -/
noncomputable def FixedActualCSPRoutingResources.routedStepLabelWordsProgram
    (R : FixedActualCSPRoutingResources palette L) :
    Program (List (List Bool) × FinitePermutationTable)
      (List (List Bool))
      (prodBitEncoding (listBitEncoding bitstringEncoding)
        finitePermutationTableBitEncoding)
      (listBitEncoding bitstringEncoding) := by
  let W := listBitEncoding bitstringEncoding
  let T := finitePermutationTableBitEncoding
  let Input := prodBitEncoding W T
  let current : Program _ _ Input W := projectFirst W T
  let table : Program _ _ Input T := projectSecond W T
  let direct := R.directRouteLabelWordsProgram.comp table
  let inverse := R.inverseRouteLabelWordsProgram.comp table
  let crossing : Program _ _ Input W :=
    constant Input W R.chosenCrossing.labelWords
  let curl : Program _ _ Input W :=
    constant Input W R.chosenInverseCurl.labelWords
  let first := (appendFramedList bitstringEncoding).comp
    (direct.fanout current)
  let second := (appendFramedList bitstringEncoding).comp
    (first.fanout inverse)
  let third := (appendFramedList bitstringEncoding).comp
    (second.fanout crossing)
  exact (appendFramedList bitstringEncoding).comp
    (third.fanout curl)

/-- The routed step label program writes the label words after one step. -/
@[simp] theorem FixedActualCSPRoutingResources.routedStepLabelWordsProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (current : List (List Bool))
    (table : FinitePermutationTable) :
    R.routedStepLabelWordsProgram.run (current, table) =
      (R.directRouteLabelWordsProgram.run table ++ current ++
        R.inverseRouteLabelWordsProgram.run table ++
        R.chosenCrossing.labelWords ++
        R.chosenInverseCurl.labelWords) := by
  simp [routedStepLabelWordsProgram]

/-- The positive-width same-width terminal sandwich has no final
last-pair crossing or inverse curl. -/
noncomputable def FixedActualCSPRoutingResources.routedTerminalLabelWordsProgram
    (R : FixedActualCSPRoutingResources palette L) :
    Program (List (List Bool) × FinitePermutationTable)
      (List (List Bool))
      (prodBitEncoding (listBitEncoding bitstringEncoding)
        finitePermutationTableBitEncoding)
      (listBitEncoding bitstringEncoding) := by
  let W := listBitEncoding bitstringEncoding
  let T := finitePermutationTableBitEncoding
  let Input := prodBitEncoding W T
  let current : Program _ _ Input W := projectFirst W T
  let table : Program _ _ Input T := projectSecond W T
  let direct := R.directRouteLabelWordsProgram.comp table
  let inverse := R.inverseRouteLabelWordsProgram.comp table
  let first := (appendFramedList bitstringEncoding).comp
    (direct.fanout current)
  exact (appendFramedList bitstringEncoding).comp
    (first.fanout inverse)

/-- The routed terminal label program writes the terminal label words. -/
@[simp] theorem FixedActualCSPRoutingResources.routedTerminalLabelWordsProgram_run
    (R : FixedActualCSPRoutingResources palette L)
    (current : List (List Bool))
    (table : FinitePermutationTable) :
    R.routedTerminalLabelWordsProgram.run (current, table) =
      R.directRouteLabelWordsProgram.run table ++ current ++
        R.inverseRouteLabelWordsProgram.run table := by
  simp [routedTerminalLabelWordsProgram]

end SymPlGH.Bridge
