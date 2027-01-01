module

public import SymPlGH.Problem.OpenFoldRootPriceRead

/-!
# Store the corner and root prices in one calibration table
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.NativeOwner SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Table" => CheckerboardCornerCalibrations G k
local notation "TB" => checkerboardCornerCalibrationBits G k
local notation "LB" => scalarLedgerBits G k
abbrev N_checkerboardRootCalibrationTable := natBitEncoding
abbrev CheckerboardRootCalibrationTable.Cell := prodBitEncoding N_checkerboardRootCalibrationTable (scalarLedgerBits G k)
open CheckerboardRootCalibrationTable
abbrev RootPrices := listBitEncoding (scalarLedgerBits G k)
abbrev CheckerboardRootCalibrationTable.Sections := prodBitEncoding (checkerboardCornerCalibrationBits G k) (RootPrices (G := G) (k := k))
private abbrev Step := fieldedCheckerboardStepBits

/-- The first row records the length of the original corner section.
The suffix gives one price per root in written roster order. -/
def checkerboardPackRootCalibrationsProgram :
    Program (Table × List E) Table (Sections (G := G) (k := k)) (TB) := by
  let corners := projectFirst (TB) (RootPrices (G := G) (k := k))
  let prices := projectSecond (TB) (RootPrices (G := G) (k := k))
  let header := (singletonFramedList (Cell (G := G) (k := k))).comp
    (((lengthFramedList (Cell (G := G) (k := k))).comp corners).fanout
      (constant (Sections (G := G) (k := k)) (LB) 1))
  let rootRows := (mapFramedList ((constant (LB) N_checkerboardRootCalibrationTable 0).fanout (Program.identity (LB)))).comp prices
  let tail := (appendFramedList (Cell (G := G) (k := k))).comp (corners.fanout rootRows)
  exact (appendFramedList (Cell (G := G) (k := k))).comp (header.fanout tail)

/-- Recover the corner table and the prices at the current root ordinals. -/
def checkerboardReadRootCalibrationsProgram :
    Program Table (Table × List E) (TB) (Sections (G := G) (k := k)) := by
  let cell := Cell (G := G) (k := k)
  let head := (selectFramedListGetD cell (0,1)).comp ((constant (TB) N_checkerboardRootCalibrationTable 0).fanout (Program.identity (TB)))
  let length := (projectFirst N_checkerboardRootCalibrationTable (LB)).comp head
  let body := dropFirstFramedList cell
  let cuts := length.fanout body
  let corners := (takeFramedList cell).comp cuts
  let prices := (mapFramedList (projectSecond N_checkerboardRootCalibrationTable (LB))).comp ((dropVariableFramedList cell).comp cuts)
  exact corners.fanout prices

/-- Packing root calibrations returns the header row `(corners.length, 1)` followed by the corner
    rows and one row `(0, fee)` per price. -/
theorem checkerboardPackRootCalibrationsProgram_run (corners : Table) (prices : List E) :
    (checkerboardPackRootCalibrationsProgram (G := G) (k := k)).run (corners,prices) =
      (corners.length,1) :: (corners ++ prices.map (fun fee => (0,fee))) := by
  have fill : ((constant (LB) N_checkerboardRootCalibrationTable 0).fanout (Program.identity (LB))).run = fun fee => (0,fee) := by
    funext _
    simp only [Program.fanout_run,constant_run,Program.identity_run]
  simp only [checkerboardPackRootCalibrationsProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,constant_run,lengthFramedList_run,mapFramedList_run,fill,
    singletonFramedList_run,appendFramedList_run,List.singleton_append]

/-- Reading a packed calibration table recovers its corner and price sections. -/
@[simp] theorem checkerboardReadRootCalibrationsProgram_pack (corners : Table) (prices : List E) :
    (checkerboardReadRootCalibrationsProgram (G := G) (k := k)).run
      ((checkerboardPackRootCalibrationsProgram (G := G) (k := k)).run (corners,prices)) = (corners,prices) := by
  rw [checkerboardPackRootCalibrationsProgram_run]
  simp only [checkerboardReadRootCalibrationsProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,selectFramedListGetD_run,Program.identity_run,constant_run,
    dropFirstFramedList_run,takeFramedList_run,dropVariableFramedList_run,mapFramedList_run,
    List.getElem?_cons_zero,Option.getD_some,List.drop_succ_cons,List.drop_zero,List.take_left,
    List.drop_left,List.map_map,Function.comp_def,List.map_id_fun',id_eq]

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Word" => CheckerboardPaidWordState G k Kind a w cols
local notation "WB" => checkerboardPaidWordStateBits G k a w cols kindBits
private abbrev Layout := checkerboardMacroPlacementBits
local notation "State" => Word × (CheckerboardMacroPlacement × Table)
local notation "SB" => prodBitEncoding (WB) (prodBitEncoding Layout (TB))

local notation "PaidState" => Word × ((CheckerboardMacroPlacement × Table) × E)
local notation "PaidBits" => prodBitEncoding (WB) (prodBitEncoding (prodBitEncoding Layout (TB)) (LB))

variable {Input : Type} (inputBits : BitEncoding Input)

local notation "Plain" => Word × CheckerboardMacroPlacement
local notation "PB" => prodBitEncoding (WB) Layout
local notation "Advance" => Program (Plain × FieldedCheckerboardStep) (Option Plain)
  (prodBitEncoding (PB) Step) (optionBitEncoding (PB))
private abbrev Receipt := checkerboardReplayOpenFoldReceiptBits
local notation "DecoderPrice" => Program CheckerboardReplayOpenFoldReceipt (Option E) Receipt (optionBitEncoding (LB))

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W} [Finite W]

end SymPlGH.Record
