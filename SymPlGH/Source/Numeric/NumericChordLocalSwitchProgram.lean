module

public import SymPlGH.Source.Numeric.NumericChordRebasedMateProgram
public import SymPlGH.Source.Numeric.NumericChordSeparatorProgram
public import SymPlGH.Source.Fixed.FixedPairingChordAddress

/-!
# Check the local part of an addressed switch

The candidate has four ordered positions in its cut. Read the two
old mates there and check every chord in the rebased mate row for a
separating chord. The row length supplies the bounds for the scan.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_numericChordLocalSwitchProgram := natBitEncoding
abbrev NumericChordLocalSwitchProgram.LN := listBitEncoding N_numericChordLocalSwitchProgram
open NumericChordLocalSwitchProgram
abbrev NumericChordLocalSwitchProgram.NN := prodBitEncoding N_numericChordLocalSwitchProgram N_numericChordLocalSwitchProgram
abbrev B_numericChordLocalSwitchProgram := boolBitEncoding
abbrev NumericChordLocalSwitchProgram.Ends := numericChordEndpointsBits
abbrev NumericChordLocalSwitchProgram.AddressBits := prodBitEncoding N_numericChordLocalSwitchProgram Ends
abbrev NumericChordLocalSwitchProgram.RowRequestBits := prodBitEncoding LN AddressBits
abbrev LocalBits := prodBitEncoding LN Ends

noncomputable def numericChordAvoidSeparatorProgram :
    Program (NumericChordEndpoints × (ℕ × ℕ)) Bool (prodBitEncoding Ends NN) B_numericChordLocalSwitchProgram :=
  (ofFiniteDomain B_numericChordLocalSwitchProgram B_numericChordLocalSwitchProgram Bool.not).comp numericChordSeparatesProgram

@[simp] theorem numericChordAvoidSeparatorProgram_run (ends : NumericChordEndpoints) (x y : ℕ) :
    numericChordAvoidSeparatorProgram.run (ends,(x,y)) = !numericChordSeparatesProgram.run (ends,(x,y)) := rfl

noncomputable def numericChordNoSeparatorProgram :
    Program (NumericChordEndpoints × List ℕ) Bool (prodBitEncoding Ends LN) B_numericChordLocalSwitchProgram :=
  allBoolFramedListProgram.comp (indexedRetainedWordRow numericChordAvoidSeparatorProgram)

noncomputable def numericRebasedChordLocalProgram :
    Program (List ℕ × NumericChordEndpoints) Bool LocalBits B_numericChordLocalSwitchProgram := by
  let row := projectFirst LN Ends
  let ends := projectSecond LN Ends
  let first := (projectFirst NN NN).comp ends
  let second := (projectSecond NN NN).comp ends
  let a := (projectFirst N_numericChordLocalSwitchProgram N_numericChordLocalSwitchProgram).comp first
  let b := (projectSecond N_numericChordLocalSwitchProgram N_numericChordLocalSwitchProgram).comp first
  let c := (projectFirst N_numericChordLocalSwitchProgram N_numericChordLocalSwitchProgram).comp second
  let d := (projectSecond N_numericChordLocalSwitchProgram N_numericChordLocalSwitchProgram).comp second
  let mateA := (selectFramedListGetD N_numericChordLocalSwitchProgram 0).comp (a.fanout row)
  let mateC := (selectFramedListGetD N_numericChordLocalSwitchProgram 0).comp (c.fanout row)
  let hasMateA := equal.comp (mateA.fanout b)
  let hasMateC := equal.comp (mateC.fanout d)
  let ordered := numericOrderedChordEndpointsProgram.comp ends
  let avoids := numericChordNoSeparatorProgram.comp (ends.fanout row)
  exact andBoolProgram.comp (hasMateA.fanout
    (andBoolProgram.comp (hasMateC.fanout (andBoolProgram.comp (ordered.fanout avoids)))))

/-- Check the chosen two chords on the printed mate row in its original cut. -/
noncomputable def numericChordLocalSwitchProgram :
    Program (List ℕ × (ℕ × NumericChordEndpoints)) Bool RowRequestBits B_numericChordLocalSwitchProgram := by
  let row := projectFirst LN AddressBits
  let address := projectSecond LN AddressBits
  let cut := (projectFirst N_numericChordLocalSwitchProgram Ends).comp address
  let endpoints := (projectSecond N_numericChordLocalSwitchProgram Ends).comp address
  let rebased := numericChordRebaseMateRowProgram.comp (row.fanout cut)
  exact numericRebasedChordLocalProgram.comp (rebased.fanout endpoints)

end SymPlGH.Source
