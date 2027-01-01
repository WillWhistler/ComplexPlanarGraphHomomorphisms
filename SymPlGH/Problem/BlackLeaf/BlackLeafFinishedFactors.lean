module

public import SymPlGH.Problem.BlackLeaf.BlackLeafRetiredState
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Read the two original factors of the retiring group

The final two concatenations link the original selected host
and the transported tip to the ending unit. Their addresses are
read directly from the compressed word table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

abbrev N_blackLeafFinishedFactors := natBitEncoding
abbrev B_blackLeafFinishedFactors := boolBitEncoding
abbrev P_blackLeafFinishedFactors := prodBitEncoding N_blackLeafFinishedFactors N_blackLeafFinishedFactors
abbrev W_blackLeafFinishedFactors := addressedWordBits
abbrev Row_blackLeafFinishedFactors := addressedWordRowBits
abbrev BlackLeafFinishedFactors.Cursor := WordCursor.cursorRowBits
open BlackLeafFinishedFactors
abbrev Mark_blackLeafFinishedFactors := optionBitEncoding (prodBitEncoding N_blackLeafFinishedFactors B_blackLeafFinishedFactors)

def groupedWordCatProgram : Program GroupedWordState (Option (ℕ × ℕ))
    groupedWordStateBits (optionBitEncoding P_blackLeafFinishedFactors) := by
  let words := projectFirst W_blackLeafFinishedFactors N_blackLeafFinishedFactors
  let number := projectSecond W_blackLeafFinishedFactors N_blackLeafFinishedFactors
  let read := (selectFramedListGetD Row_blackLeafFinishedFactors ((WordNode.empty : WordNode ℕ ℕ).addressedRow)).comp (number.fanout words)
  let op := (projectSecond Mark_blackLeafFinishedFactors Cursor).comp read
  let live := (projectFirst B_blackLeafFinishedFactors (prodBitEncoding B_blackLeafFinishedFactors P_blackLeafFinishedFactors)).comp op
  let tail := (projectSecond B_blackLeafFinishedFactors (prodBitEncoding B_blackLeafFinishedFactors P_blackLeafFinishedFactors)).comp op
  let dual := (projectFirst B_blackLeafFinishedFactors P_blackLeafFinishedFactors).comp tail
  let pair := (projectSecond B_blackLeafFinishedFactors P_blackLeafFinishedFactors).comp tail
  let isCat := ofFiniteDomain (prodBitEncoding B_blackLeafFinishedFactors B_blackLeafFinishedFactors) B_blackLeafFinishedFactors (fun bits => bits.1 && !bits.2)
  exact (selectByBool (optionBitEncoding P_blackLeafFinishedFactors)).comp
    ((isCat.comp (live.fanout dual)).fanout
      (((optionSome P_blackLeafFinishedFactors).comp pair).fanout (constant groupedWordStateBits (optionBitEncoding P_blackLeafFinishedFactors) none)))

/-- Locate the old host, transported tip, and the actual ending
unit address without expanding either physical word. -/
def blackLeafPreCounitFactorsProgram : Program BlackLeafNumberedTip (Option (ℕ × ℕ × ℕ))
    blackLeafNumberedTipBits (optionBitEncoding (prodBitEncoding N_blackLeafFinishedFactors P_blackLeafFinishedFactors)) := by
  let state := projectSecond N_blackLeafFinishedFactors groupedWordStateBits
  let words := (projectFirst W_blackLeafFinishedFactors N_blackLeafFinishedFactors).comp state
  let cat := groupedWordCatProgram.comp state
  let top := (optionGetD P_blackLeafFinishedFactors (0,0)).comp cat
  let host := (projectFirst N_blackLeafFinishedFactors N_blackLeafFinishedFactors).comp top
  let tail := (projectSecond N_blackLeafFinishedFactors N_blackLeafFinishedFactors).comp top
  let read := groupedWordCatProgram.comp (words.fanout tail)
  let root := (optionGetD P_blackLeafFinishedFactors (0,0)).comp read
  let bits := optionBitEncoding (prodBitEncoding N_blackLeafFinishedFactors P_blackLeafFinishedFactors)
  let valid := andBoolProgram.comp (((optionIsSome P_blackLeafFinishedFactors).comp cat).fanout ((optionIsSome P_blackLeafFinishedFactors).comp read))
  exact (selectByBool bits).comp (valid.fanout
    (((optionSome (prodBitEncoding N_blackLeafFinishedFactors P_blackLeafFinishedFactors)).comp (host.fanout root)).fanout (constant blackLeafNumberedTipBits bits none)))

end SymPlGH.Record
