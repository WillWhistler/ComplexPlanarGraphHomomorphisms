module

public import SymPlGH.Problem.Entrance.EntranceHalfLaneSocketRows
public import SymPlGH.Problem.Source.SourceOneHalfLaneRoster
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Pair each original comparison key with its printed socket word

The slot and the two forward half-words use the same comparison
rank. The paid input reads the target followed by the reversed source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

abbrev N_entranceSelfComparisonPicks := natBitEncoding
abbrev B_entranceSelfComparisonPicks := boolBitEncoding
abbrev Pair_entranceSelfComparisonPicks := prodBitEncoding N_entranceSelfComparisonPicks N_entranceSelfComparisonPicks
abbrev Socket_entranceSelfComparisonPicks := templateSocketBits
abbrev Word_entranceSelfComparisonPicks := listBitEncoding Socket_entranceSelfComparisonPicks
abbrev EntranceSelfComparisonPicks.Both := entranceHalfLaneSocketPairBits
open EntranceSelfComparisonPicks
abbrev Output_entranceSelfComparisonPicks := listBitEncoding entranceComparisonSelectionBits

def twoDirectionNumeralsProgram : Program (ℕ × ℕ) (List ℕ) Pair_entranceSelfComparisonPicks (listBitEncoding N_entranceSelfComparisonPicks) :=
  listFixedPrograms Pair_entranceSelfComparisonPicks N_entranceSelfComparisonPicks [projectFirst N_entranceSelfComparisonPicks N_entranceSelfComparisonPicks,projectSecond N_entranceSelfComparisonPicks N_entranceSelfComparisonPicks]

/-- Retain the two original directed labels in the same order
used by the costed lane writer. -/
def entranceDirectedSlotNumeralsProgram :
    Program (List (ℕ × ℕ)) (List ℕ) (listBitEncoding Pair_entranceSelfComparisonPicks) (listBitEncoding N_entranceSelfComparisonPicks) :=
  (flattenFramedList N_entranceSelfComparisonPicks).comp (mapFramedList twoDirectionNumeralsProgram)

def selfComparisonPickProgram : Program (ℕ × (List TemplateSocket × List TemplateSocket))
    EntranceComparisonSelection (prodBitEncoding N_entranceSelfComparisonPicks Both) entranceComparisonSelectionBits := by
  let inBits := prodBitEncoding N_entranceSelfComparisonPicks Both
  let bankWords := projectSecond N_entranceSelfComparisonPicks Both
  let label := projectFirst N_entranceSelfComparisonPicks Both
  let source := (reverseFramedList Socket_entranceSelfComparisonPicks).comp ((projectFirst Word_entranceSelfComparisonPicks Word_entranceSelfComparisonPicks).comp bankWords)
  let target := (projectSecond Word_entranceSelfComparisonPicks Word_entranceSelfComparisonPicks).comp bankWords
  let physical := (appendFramedList Socket_entranceSelfComparisonPicks).comp (target.fanout source)
  exact ((constant inBits B_entranceSelfComparisonPicks true).fanout (label.fanout label)).fanout physical

/-- Write one actual self-comparison selection per original label.
The checked socket column has the same length as the label list. -/
def entranceSelfComparisonPicksProgram :
    Program (List ℕ × List (List TemplateSocket × List TemplateSocket)) (List EntranceComparisonSelection)
      (prodBitEncoding (listBitEncoding N_entranceSelfComparisonPicks) (listBitEncoding Both)) Output_entranceSelfComparisonPicks :=
  (mapFramedList selfComparisonPickProgram).comp (zipFramedListsWithDefault N_entranceSelfComparisonPicks Both ([],[]))

end SymPlGH.TwoSorted.NativeSourceOneRoster
