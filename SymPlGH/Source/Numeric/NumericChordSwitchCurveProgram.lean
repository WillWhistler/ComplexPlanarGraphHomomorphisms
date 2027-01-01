module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityQueryProgram
public import SymPlGH.Source.Fixed.FixedPairingChordAddress
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Check the two curve conditions of an addressed switch

A single numeric reachability run from the first flag gives both
answers. No boundary flag may occur in its reached row, and the
second flag must also be absent.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev N_numericChordSwitchCurveProgram := natBitEncoding
abbrev NumericChordSwitchCurveProgram.LN := listBitEncoding N_numericChordSwitchCurveProgram
open NumericChordSwitchCurveProgram
abbrev NumericChordSwitchCurveProgram.NN := prodBitEncoding N_numericChordSwitchCurveProgram N_numericChordSwitchCurveProgram
abbrev B_numericChordSwitchCurveProgram := boolBitEncoding
abbrev NumericChordSwitchCurveProgram.MapTables := prodBitEncoding LN LN

/-- The flag mate column, physical edge column and boundary flag roster. -/
abbrev NumericCurveTables := (List ℕ × List ℕ) × List ℕ

/-- The bit encoding of curve tables: map tables and a number list. -/
abbrev numericCurveTablesBits := prodBitEncoding MapTables LN
abbrev NumericChordSwitchCurveProgram.RequestBits := prodBitEncoding numericCurveTablesBits NN

noncomputable def numericFlagAbsentProgram :
    Program (ℕ × List ℕ) Bool (prodBitEncoding N_numericChordSwitchCurveProgram LN) B_numericChordSwitchCurveProgram :=
  (ofFiniteDomain B_numericChordSwitchCurveProgram B_numericChordSwitchCurveProgram Bool.not).comp numericRowMemberProgram

@[simp] theorem numericFlagAbsentProgram_run (flag : ℕ) (row : List ℕ) :
    numericFlagAbsentProgram.run (flag,row) = decide (flag ∉ row) := by
  simp [numericFlagAbsentProgram]

noncomputable def numericNoBoundaryReachedProgram :
    Program (List ℕ × List ℕ) Bool (prodBitEncoding LN LN) B_numericChordSwitchCurveProgram :=
  allBoolFramedListProgram.comp (retainedWordRow (numericFlagAbsentProgram.comp (swapProduct LN N_numericChordSwitchCurveProgram)))

abbrev ReachedBits := prodBitEncoding LN (prodBitEncoding LN N_numericChordSwitchCurveProgram)

noncomputable def numericReachedCurveTestProgram :
    Program (List ℕ × (List ℕ × ℕ)) Bool ReachedBits B_numericChordSwitchCurveProgram := by
  let reached := projectFirst LN (prodBitEncoding LN N_numericChordSwitchCurveProgram)
  let tests := projectSecond LN (prodBitEncoding LN N_numericChordSwitchCurveProgram)
  let boundary := (projectFirst LN N_numericChordSwitchCurveProgram).comp tests
  let second := (projectSecond LN N_numericChordSwitchCurveProgram).comp tests
  let closed := numericNoBoundaryReachedProgram.comp (reached.fanout boundary)
  let separate := numericFlagAbsentProgram.comp (second.fanout reached)
  exact andBoolProgram.comp (closed.fanout separate)

/-- Test closure of the first curve and its separation from the
second selected curve, using the same computed reached set. -/
noncomputable def numericChordSwitchCurveProgram :
    Program (NumericCurveTables × (ℕ × ℕ)) Bool RequestBits B_numericChordSwitchCurveProgram := by
  let source := projectFirst numericCurveTablesBits NN
  let flags := projectSecond numericCurveTablesBits NN
  let first := (projectFirst N_numericChordSwitchCurveProgram N_numericChordSwitchCurveProgram).comp flags
  let second := (projectSecond N_numericChordSwitchCurveProgram N_numericChordSwitchCurveProgram).comp flags
  let transitions := (projectFirst MapTables LN).comp source
  let boundary := (projectSecond MapTables LN).comp source
  let reached := numericMapReachabilityProgram.comp (transitions.fanout first)
  exact numericReachedCurveTestProgram.comp (reached.fanout (boundary.fanout second))

end SymPlGH.Source
