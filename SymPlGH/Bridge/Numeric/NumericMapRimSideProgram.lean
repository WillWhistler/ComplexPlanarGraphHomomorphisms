module

public import SymPlGH.Source.Map.MapRimSide
public import SymPlGH.Bridge.Numeric.NumericMapReachabilityQueryProgram
public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceTableProgram
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.BooleanNumericRows

/-!
# Compute the side of a rim from the printed dart tables

The two transitions at each doubled dart are computed from the numbered
rotation, pairing and rim-edge rows. To read an absolute side, the program
tests reachability from the written seeds to the target's true state.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian

abbrev N_numericMapRimSideProgram := natBitEncoding
abbrev B_numericMapRimSideProgram := boolBitEncoding
abbrev NumericMapRimSideProgram.L := listBitEncoding N_numericMapRimSideProgram
open NumericMapRimSideProgram
abbrev NumericMapRimSideProgram.Bits := listBitEncoding B_numericMapRimSideProgram
abbrev NumericMapRimSideProgram.Tables := prodBitEncoding L L
abbrev NumericMapRimSideProgram.Seed := prodBitEncoding N_numericMapRimSideProgram B_numericMapRimSideProgram
abbrev NumericMapRimSideProgram.Seeds := listBitEncoding Seed
abbrev NumericMapRimSideProgram.Rim := prodBitEncoding Tables Bits
abbrev NumericMapRimSideProgram.Input := prodBitEncoding Rim Seeds
abbrev StepTable := prodBitEncoding L Bits

noncomputable def rimSideNumberProgram : Program (ℕ × Bool) ℕ Seed N_numericMapRimSideProgram := by
  let dart := projectFirst N_numericMapRimSideProgram B_numericMapRimSideProgram
  let bit := boolToNatProgram.comp (projectSecond N_numericMapRimSideProgram B_numericMapRimSideProgram)
  exact add.comp ((add.comp (dart.fanout dart)).fanout bit)

@[simp] theorem rimSideNumberProgram_run (dart : ℕ) (bit : Bool) :
    rimSideNumberProgram.run (dart, bit) = 2 * dart + bit.toNat := by
  simp [rimSideNumberProgram, two_mul]

def liftedRimStep (row : List ℕ × List Bool) (index : ℕ) : ℕ :=
  let dart := index / 2
  let bit := decide (index % 2 = 1)
  2 * row.1[dart]?.getD 0 + (bit ^^ row.2[dart]?.getD false).toNat

noncomputable def liftedRimStepProgram :
    Program ((List ℕ × List Bool) × (ℕ × ℕ)) ℕ
      (prodBitEncoding StepTable (prodBitEncoding N_numericMapRimSideProgram N_numericMapRimSideProgram)) N_numericMapRimSideProgram := by
  let I := prodBitEncoding N_numericMapRimSideProgram N_numericMapRimSideProgram
  let row := projectFirst StepTable I
  let index := (projectFirst N_numericMapRimSideProgram N_numericMapRimSideProgram).comp (projectSecond StepTable I)
  let dart := divTwo.comp index
  let target := (selectFramedListGetD N_numericMapRimSideProgram 0).comp (dart.fanout ((projectFirst L Bits).comp row))
  let mark := (selectFramedListGetD B_numericMapRimSideProgram false).comp (dart.fanout ((projectSecond L Bits).comp row))
  let xor := ofFiniteDomain (prodBitEncoding B_numericMapRimSideProgram B_numericMapRimSideProgram) B_numericMapRimSideProgram (fun p => p.1 ^^ p.2)
  let bit := xor.comp ((parity.comp index).fanout mark)
  exact rimSideNumberProgram.comp (target.fanout bit)

@[simp] theorem liftedRimStepProgram_run (row : List ℕ × List Bool) (i x : ℕ) :
    liftedRimStepProgram.run (row, (i, x)) = liftedRimStep row i := by
  simp [liftedRimStepProgram, liftedRimStep]

def liftedRimStepTable (row : List ℕ × List Bool) : List ℕ :=
  (row.1 ++ row.1).mapIdx (fun i _ => liftedRimStep row i)

noncomputable def liftedRimStepTableProgram :
    Program (List ℕ × List Bool) (List ℕ) StepTable L := by
  let targets := projectFirst L Bits
  let double := (appendFramedList N_numericMapRimSideProgram).comp (targets.fanout targets)
  let indexed := (enumerateFramedList N_numericMapRimSideProgram).comp double
  exact (retainedWordRow liftedRimStepProgram).comp ((Program.identity StepTable).fanout indexed)

@[simp] theorem liftedRimStepTableProgram_run (row : List ℕ × List Bool) :
    liftedRimStepTableProgram.run row = liftedRimStepTable row := by
  simp only [liftedRimStepTableProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    retainedWordRow_run, enumerateFramedList_run, appendFramedList_run, projectFirst_run]
  simp [liftedRimStepTable, List.mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def]

/-- The numeric face/pairing cover, compiled from the ordinary map tables
and one Boolean mark per original dart. -/
noncomputable def numericMapRimSideCoverProgram :
    Program ((List ℕ × List ℕ) × List Bool) (List ℕ × List ℕ) Rim Tables := by
  let data := projectFirst Tables Bits
  let faces := numericMapFaceTableProgram.comp data
  let pairs := (projectSecond L L).comp data
  let marks := projectSecond Tables Bits
  exact (liftedRimStepTableProgram.comp (faces.fanout (constant Rim Bits []))).fanout
    (liftedRimStepTableProgram.comp (pairs.fanout marks))

noncomputable def seededSideColumnProgram :
    Program (((List ℕ × List ℕ) × List ℕ) × (ℕ × ℕ)) Bool
      (prodBitEncoding (prodBitEncoding Tables L) (prodBitEncoding N_numericMapRimSideProgram N_numericMapRimSideProgram)) B_numericMapRimSideProgram := by
  let I := prodBitEncoding N_numericMapRimSideProgram N_numericMapRimSideProgram
  let context := projectFirst (prodBitEncoding Tables L) I
  let tables := (projectFirst Tables L).comp context
  let starts := (projectSecond Tables L).comp context
  let dart := (projectFirst N_numericMapRimSideProgram N_numericMapRimSideProgram).comp (projectSecond (prodBitEncoding Tables L) I)
  let target := twoMulAddOne.comp dart
  let queryContext := projectFirst (prodBitEncoding Tables N_numericMapRimSideProgram) N_numericMapRimSideProgram
  let first := (projectFirst Tables N_numericMapRimSideProgram).comp queryContext
  let seed := projectSecond (prodBitEncoding Tables N_numericMapRimSideProgram) N_numericMapRimSideProgram
  let last := (projectSecond Tables N_numericMapRimSideProgram).comp queryContext
  let fromSeed := numericMapReachabilityQueryProgram.comp ((first.fanout seed).fanout last)
  exact anyBoolFramedListProgram.comp
    ((retainedWordRow fromSeed).comp ((tables.fanout target).fanout starts))

/-- Propagate the sparse seed row across the actual face and edge table,
emitting one Boolean per original dart. -/
noncomputable def numericMapRimSidesProgram :
    Program (((List ℕ × List ℕ) × List Bool) × List (ℕ × Bool)) (List Bool) Input Bits := by
  let map := projectFirst Rim Seeds
  let starts := (mapFramedList rimSideNumberProgram).comp (projectSecond Rim Seeds)
  let cover := numericMapRimSideCoverProgram.comp map
  let darts := (enumerateFramedList N_numericMapRimSideProgram).comp ((projectFirst L L).comp ((projectFirst Tables Bits).comp map))
  exact (retainedWordRow seededSideColumnProgram).comp ((cover.fanout starts).fanout darts)

end SymPlGH.Bridge
