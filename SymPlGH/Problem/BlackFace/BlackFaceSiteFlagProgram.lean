module

public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardDartRows
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Ordered site flags from the original darts

At each dart the writer emits its signed edge arm if present, then
the occurrence of the following black angle if present. The rows
can be flattened in inverse rotation order. A flag keeps its
numeric address, whether it carries a face leaf, and its precise old
dart address. The wire ranges are left arms, right arms, then one
leaf per original edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev BlackFaceSiteFlagProgram.N := natBitEncoding
open BlackFaceSiteFlagProgram
abbrev B_blackFaceSiteFlagProgram := boolBitEncoding
abbrev Row_blackFaceSiteFlagProgram := listBitEncoding N
abbrev Rows_blackFaceSiteFlagProgram := listBitEncoding Row_blackFaceSiteFlagProgram
abbrev BlackFaceSiteFlagProgram.Bits := listBitEncoding B_blackFaceSiteFlagProgram

/-- The compact negative edge roster and the dense black-dart bits. -/
abbrev ExteriorSiteData := List ℕ × List Bool
/-- The bit encoding of pairs of `Row` and `Bits`. -/
abbrev exteriorSiteDataBits := prodBitEncoding Row_blackFaceSiteFlagProgram Bits

/-- A numeric flag, its face-leaf bit, and its original dart. -/
abbrev ExteriorSiteFlag := ℕ × (Bool × ℕ)
/-- The bit encoding of site flags. -/
abbrev exteriorSiteFlagBits := prodBitEncoding N (prodBitEncoding B_blackFaceSiteFlagProgram N)
abbrev BlackFaceSiteFlagProgram.Flags := listBitEncoding exteriorSiteFlagBits

/-- The old incidence in its original direction is retained even
when both a signed edge arm and a leaf occur at that dart. -/
def checkerboardExteriorSiteFlagsAt (data : ExteriorSiteData) (dart : ℕ) : List ExteriorSiteFlag :=
  let edge := dart / 2
  let rank := data.1.idxOf edge
  let left := dart % 2 = 1
  let arm := 2 * (if left then rank else data.1.length + rank)
  let leaf := 2 * (2 * data.1.length + edge)
  (if rank < data.1.length then [(arm,false,dart)] else []) ++
    (if data.2[dart]?.getD false then [(leaf,true,dart)] else [])

def BlackFaceSiteFlagProgram.double : Program ℕ ℕ N N :=
  add.comp ((Program.identity N).fanout (Program.identity N))

@[simp] theorem BlackFaceSiteFlagProgram.double_run (n : ℕ) : double.run n = 2*n := by
  simp [double,Nat.two_mul]

abbrev BlackFaceSiteFlagProgram.Entry := prodBitEncoding exteriorSiteDataBits N

def armNumberAndRank : Program (ExteriorSiteData × ℕ) (ℕ × ℕ) Entry (prodBitEncoding N N) := by
  let negatives := (projectFirst Row_blackFaceSiteFlagProgram Bits).comp (projectFirst exteriorSiteDataBits N)
  let dart := projectSecond exteriorSiteDataBits N
  let edge := divTwo.comp dart
  let rank := (firstIndexFramedList N).comp (edge.fanout negatives)
  let count := (lengthFramedList N).comp negatives
  let rightIndex := add.comp (count.fanout rank)
  let index := (selectByBool N).comp ((parity.comp dart).fanout (rank.fanout rightIndex))
  exact (double.comp index).fanout rank

def signedArmFlags : Program (ExteriorSiteData × ℕ) (List ExteriorSiteFlag) Entry Flags := by
  let negatives := (projectFirst Row_blackFaceSiteFlagProgram Bits).comp (projectFirst exteriorSiteDataBits N)
  let count := (lengthFramedList N).comp negatives
  let dart := projectSecond exteriorSiteDataBits N
  let number := (projectFirst N N).comp armNumberAndRank
  let rank := (projectSecond N N).comp armNumberAndRank
  let present := lessThan.comp (rank.fanout count)
  let tag := (constant Entry B_blackFaceSiteFlagProgram false).fanout dart
  let singleton := (singletonFramedList exteriorSiteFlagBits).comp (number.fanout tag)
  exact (selectByBool Flags).comp (present.fanout (singleton.fanout (constant Entry Flags [])))

def blackLeafFlags : Program (ExteriorSiteData × ℕ) (List ExteriorSiteFlag) Entry Flags := by
  let retained := projectFirst exteriorSiteDataBits N
  let negatives := (projectFirst Row_blackFaceSiteFlagProgram Bits).comp retained
  let count := (lengthFramedList N).comp negatives
  let bits := (projectSecond Row_blackFaceSiteFlagProgram Bits).comp retained
  let dart := projectSecond exteriorSiteDataBits N
  let edge := divTwo.comp dart
  let present := (selectFramedListGetD B_blackFaceSiteFlagProgram false).comp (dart.fanout bits)
  let number := double.comp (add.comp ((double.comp count).fanout edge))
  let tag := (constant Entry B_blackFaceSiteFlagProgram true).fanout dart
  let singleton := (singletonFramedList exteriorSiteFlagBits).comp (number.fanout tag)
  exact (selectByBool Flags).comp (present.fanout (singleton.fanout (constant Entry Flags [])))

/-- Paid local printing for one dart, retaining both events if its
signed arm and its black corner are incident at this end. -/
def checkerboardExteriorSiteFlagsAtProgram :
    Program (ExteriorSiteData × ℕ) (List ExteriorSiteFlag) Entry Flags :=
  (appendFramedList exteriorSiteFlagBits).comp (signedArmFlags.fanout blackLeafFlags)

/-- Running `checkerboardExteriorSiteFlagsAtProgram` on `(data,dart)` returns
    `checkerboardExteriorSiteFlagsAt data dart`. -/
@[simp] theorem checkerboardExteriorSiteFlagsAtProgram_run (data : ExteriorSiteData) (dart : ℕ) :
    checkerboardExteriorSiteFlagsAtProgram.run (data,dart) = checkerboardExteriorSiteFlagsAt data dart := by
  simp only [checkerboardExteriorSiteFlagsAtProgram, checkerboardExteriorSiteFlagsAt, signedArmFlags,
    blackLeafFlags, armNumberAndRank, Program.comp_run, Program.fanout_run, appendFramedList_run,
    singletonFramedList_run, selectByBool_run, projectFirst_run, projectSecond_run, firstIndexFramedList_run,
    lengthFramedList_run, selectFramedListGetD_run, lessThan_run, constant_run, divTwo_run, parity_run,
    double_run, add_run, decide_eq_true_eq]

/-- Concatenate the local events in one supplied original cyclic
row. An empty original row gives an empty output row. -/
def checkerboardExteriorSiteRowProgram :
    Program (ExteriorSiteData × List ℕ) (List ExteriorSiteFlag)
      (prodBitEncoding exteriorSiteDataBits Row_blackFaceSiteFlagProgram) Flags :=
  (flattenFramedList exteriorSiteFlagBits).comp (retainedWordRow checkerboardExteriorSiteFlagsAtProgram)

/-- Running `checkerboardExteriorSiteRowProgram` on `(data,row)` returns `row.flatMap
    (checkerboardExteriorSiteFlagsAt data)`. -/
@[simp] theorem checkerboardExteriorSiteRowProgram_run (data : ExteriorSiteData) (row : List ℕ) :
    checkerboardExteriorSiteRowProgram.run (data,row) = row.flatMap (checkerboardExteriorSiteFlagsAt data) := by
  simp only [checkerboardExteriorSiteRowProgram,Program.comp_run,flattenFramedList_run,retainedWordRow_run,
    checkerboardExteriorSiteFlagsAtProgram_run,List.flatMap_def]

/-- Transport every original cyclic row in its given site order. -/
def checkerboardExteriorSiteRowsProgram :
    Program (ExteriorSiteData × List (List ℕ)) (List (List ExteriorSiteFlag))
      (prodBitEncoding exteriorSiteDataBits Rows_blackFaceSiteFlagProgram) (listBitEncoding Flags) :=
  retainedWordRow checkerboardExteriorSiteRowProgram

/-- The exterior site rows program replaces each entry of each row by its exterior site flags. -/
@[simp] theorem checkerboardExteriorSiteRowsProgram_run (data : ExteriorSiteData) (rows : List (List ℕ)) :
    checkerboardExteriorSiteRowsProgram.run (data,rows) =
      rows.map (fun row => row.flatMap (checkerboardExteriorSiteFlagsAt data)) := by
  simp only [checkerboardExteriorSiteRowsProgram,retainedWordRow_run,checkerboardExteriorSiteRowProgram_run]

end SymPlGH.Record
