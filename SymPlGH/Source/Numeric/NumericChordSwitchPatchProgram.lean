module

public import SymPlGH.Source.Numeric.NumericChordSeparatorProgram
public import SymPlGH.Source.Fixed.FixedPairingChordSwitch
public import SymPlGH.Algorithm.Pfaffian.NumericOrbitScanBridge
public import SymPlGH.Complexity.Structured.FramedListSet

/-!
# Install the four new partners in a framed mate column

This update is used on the selected local mate row and on the
whole physical mate column. The two indices of each new chord
receive each other's number.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_numericChordSwitchPatchProgram := natBitEncoding
abbrev NumericChordSwitchPatchProgram.LN := listBitEncoding N_numericChordSwitchPatchProgram
open NumericChordSwitchPatchProgram
abbrev NumericChordSwitchPatchProgram.NN := prodBitEncoding N_numericChordSwitchPatchProgram N_numericChordSwitchPatchProgram
abbrev NumericChordSwitchPatchProgram.Ends := numericChordEndpointsBits
abbrev PatchBits := prodBitEncoding LN Ends

/-- Put the new a-d and b-c pairs into the supplied mate column. -/
noncomputable def numericChordSwitchPatchProgram :
    Program (List ℕ × NumericChordEndpoints) (List ℕ) PatchBits LN := by
  let column := projectFirst LN Ends
  let ends := projectSecond LN Ends
  let first := (projectFirst NN NN).comp ends
  let second := (projectSecond NN NN).comp ends
  let a := (projectFirst N_numericChordSwitchPatchProgram N_numericChordSwitchPatchProgram).comp first
  let b := (projectSecond N_numericChordSwitchPatchProgram N_numericChordSwitchPatchProgram).comp first
  let c := (projectFirst N_numericChordSwitchPatchProgram N_numericChordSwitchPatchProgram).comp second
  let d := (projectSecond N_numericChordSwitchPatchProgram N_numericChordSwitchPatchProgram).comp second
  let patchD := (setFramedList N_numericChordSwitchPatchProgram).comp ((d.fanout a).fanout column)
  let patchC := (setFramedList N_numericChordSwitchPatchProgram).comp ((c.fanout b).fanout patchD)
  let patchB := (setFramedList N_numericChordSwitchPatchProgram).comp ((b.fanout c).fanout patchC)
  exact (setFramedList N_numericChordSwitchPatchProgram).comp ((a.fanout d).fanout patchB)

/-- Running `numericChordSwitchPatchProgram` on `(column,((a,b),(c,d)))` returns `(((column.set d
    a).set c b).set b c).set a d`. -/
@[simp] theorem numericChordSwitchPatchProgram_run (column : List ℕ) (a b c d : ℕ) :
    numericChordSwitchPatchProgram.run (column,((a,b),(c,d))) =
      (((column.set d a).set c b).set b c).set a d := by
  simp [numericChordSwitchPatchProgram]

end SymPlGH.Source
