module

public import SymPlGH.Source.Checkerboard.CheckerboardPhysicalMove
public import SymPlGH.Source.Numeric.NumericCheckerboardPrefixColours
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Read the next physical branch on the live checkerboard prefix

The cut's original-address row supplies the face colour even
after the map has been renumbered. The same rooted selector
chooses the combinatorial move.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericCheckerboardPhysicalBranch.B := listBitEncoding boolBitEncoding
open NumericCheckerboardPhysicalBranch
abbrev NumericCheckerboardPhysicalBranch.C := numericDegreeTwoUpdateBits
abbrev NumericCheckerboardPhysicalBranch.M := numericCheckerboardMoveAddressBits
abbrev NumericCheckerboardPhysicalBranch.A := listBitEncoding natBitEncoding
abbrev NumericCheckerboardPhysicalBranch.S := prodBitEncoding numericCheckerboardMapBits natBitEncoding
abbrev NumericCheckerboardPhysicalBranch.O := optionBitEncoding numericCheckerboardPhysicalMoveBits

/-- Read the next move, then classify it from the original
face row and the currently surviving dart addresses. -/
noncomputable def numericCheckerboardPhysicalBranchProgram :
    Program (NumericDegreeTwoUpdate × List Bool) (Option NumericCheckerboardPhysicalMove)
      (prodBitEncoding C B) O := by
  let cut := projectFirst C B
  let original := (projectFirst A S).comp cut
  let selected := numericCheckerboardMoveSelectorProgram.comp ((projectSecond A S).comp cut)
  let move := (optionGetD M (0,0)).comp selected
  let rows := original.fanout (projectSecond C B)
  let present := (optionSome numericCheckerboardPhysicalMoveBits).comp
    (numericCheckerboardPhysicalMoveProgram.comp (move.fanout rows))
  let existsMove := (optionIsSome M).comp selected
  let absent := constant (prodBitEncoding C B) O none
  exact (selectByBool O).comp (existsMove.fanout (present.fanout absent))

/-- The physical branch program runs the move selector on the map of the cut and, when it finds a
    move, returns the physical move of that kind at its dart, read against the cut's addresses and
    the colours. -/
theorem numericCheckerboardPhysicalBranchProgram_run (cut : NumericDegreeTwoUpdate) (colours : List Bool) :
    numericCheckerboardPhysicalBranchProgram.run (cut,colours) =
      (numericCheckerboardMoveSelectorProgram.run cut.2).map
        (fun m => numericCheckerboardPhysicalMoveProgram.run (m,cut.1,colours)) := by
  let picked := numericCheckerboardMoveSelectorProgram.run cut.2
  change (if picked.isSome then
    some (numericCheckerboardPhysicalMoveProgram.run (picked.getD (0,0),cut.1,colours))
    else none) = picked.map _
  cases picked <;> rfl

namespace MapCode

open SymPlGH.Algorithm.Pfaffian

variable {source : MapCode} {well : source.WellFormed}

end MapCode
end SymPlGH.Source
