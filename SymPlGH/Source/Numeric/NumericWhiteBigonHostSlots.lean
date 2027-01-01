module

public import SymPlGH.Source.Checkerboard.CheckerboardBigonDeletion
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoRootContour
public import SymPlGH.Source.Map.MapNumericOrbitPortTour
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveContinuation
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListDropPrefix

/-!
# Read the two surviving host words at a numbered bigon

The forward face-table tours start at the two opposite flags.
Drop their first entries and reverse the surviving slots to
read each host in its physical contour direction.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity SymPlGH.Complexity.Structured
open Equiv Equiv.Perm

abbrev N_numericWhiteBigonHostSlots := natBitEncoding
abbrev NumericWhiteBigonHostSlots.Row := listBitEncoding N_numericWhiteBigonHostSlots
open NumericWhiteBigonHostSlots
abbrev NumericWhiteBigonHostSlots.Map := numericCheckerboardMapBits
abbrev NumericWhiteBigonHostSlots.Input := prodBitEncoding Map N_numericWhiteBigonHostSlots

/-- Read the two host tails at the printed white-bigon flag.
Every output entry names a surviving slot of the preceding map. -/
noncomputable def numericWhiteBigonHostSlotsProgram :
    Program (NumericCheckerboardMap × ℕ) (List ℕ × List ℕ) Input (prodBitEncoding Row Row) := by
  let map := projectFirst Map N_numericWhiteBigonHostSlots
  let dart := projectSecond Map N_numericWhiteBigonHostSlots
  let pairing := (projectSecond Row Row).comp map
  let faces := numericMapFaceTableProgram.comp map
  let lookup := selectFramedListGetD N_numericWhiteBigonHostSlots 0
  let other := lookup.comp (dart.fanout faces)
  let firstGate := lookup.comp (dart.fanout pairing)
  let secondGate := lookup.comp (other.fanout pairing)
  let tail := (reverseFramedList N_numericWhiteBigonHostSlots).comp (dropFirstFramedList N_numericWhiteBigonHostSlots)
  let first := tail.comp (numericOrbitTourProgram.comp (faces.fanout firstGate))
  let second := tail.comp (numericOrbitTourProgram.comp (faces.fanout secondGate))
  exact first.fanout second

end SymPlGH.Source
