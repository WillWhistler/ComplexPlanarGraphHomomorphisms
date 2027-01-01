module

public import SymPlGH.Problem.Checkerboard.CheckerboardCornerCalibration
public import SymPlGH.Problem.Checkerboard.CheckerboardRuntimeLedger
public import SymPlGH.Problem.Degree.DegreeTwoIssuedStemLedger
public import SymPlGH.Problem.Degree.DegreeTwoRawFanCorrection

/-!
# Retain the calibrated corner table in the paid replay
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted
open scoped Classical BigOperators

variable {G Kind Layout : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k a w cols : ℕ}
  (kindBits : BitEncoding Kind) (layoutBits : BitEncoding Layout)

local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k
local notation "Word" => CheckerboardPaidWordState G k Kind a w cols
local notation "WB" => checkerboardPaidWordStateBits G k a w cols kindBits
local notation "Table" => CheckerboardCornerCalibrations G k
local notation "TB" => checkerboardCornerCalibrationBits G k
local notation "Runtime" => Word × Layout
local notation "Calibrated" => Word × (Layout × Table)
abbrev CheckerboardCalibratedReplay.Step := fieldedCheckerboardStepBits
open CheckerboardCalibratedReplay
local notation "RB" => prodBitEncoding (WB) layoutBits
local notation "CB" => prodBitEncoding (WB) (prodBitEncoding layoutBits (TB))
local notation "Plain" => Program (Option Runtime × FieldedCheckerboardStep) (Option Runtime)
  (prodBitEncoding (optionBitEncoding (RB)) Step) (optionBitEncoding (RB))
/-- Calibrate the accepted move using the entering word, placement
and the unit table of that same cut. -/
abbrev CheckerboardCalibrationWriteProgram :=
  Program (Calibrated × FieldedCheckerboardStep) Table (prodBitEncoding (CB) Step) (TB)

local notation "Write" => CheckerboardCalibrationWriteProgram (G := G) (k := k) (a := a) (w := w) (cols := cols) kindBits layoutBits
local notation "Factor" => Program (Calibrated × FieldedCheckerboardStep) E (prodBitEncoding (CB) Step) Ledger
local notation "Paid" => Word × ((Layout × Table) × E)
local notation "PaidBits" => prodBitEncoding (WB) (prodBitEncoding (prodBitEncoding layoutBits (TB)) Ledger)

/-- A corner-only write ignores the other fields of the entering cut. -/
def checkerboardCalibrationWriteFromCorners
    (write : Program (Table × FieldedCheckerboardStep) Table (prodBitEncoding (TB) Step) (TB)) : Write :=
  let entered := projectFirst (CB) Step
  let rows := (projectSecond layoutBits (TB)).comp (projectSecond (WB) (prodBitEncoding layoutBits (TB)))
  write.comp ((rows.comp entered).fanout (projectSecond (CB) Step))

/-- The calibration write from corners runs the write program on the corner table and step. -/
@[simp] theorem checkerboardCalibrationWriteFromCorners_run
    (write : Program (Table × FieldedCheckerboardStep) Table (prodBitEncoding (TB) Step) (TB))
    (old : Calibrated) (step : FieldedCheckerboardStep) :
    (checkerboardCalibrationWriteFromCorners kindBits layoutBits write).run (old,step) =
      write.run (old.2.2,step) := by
  simp only [checkerboardCalibrationWriteFromCorners,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run]

local notation "FanProgram" =>
  Program (CheckerboardReplayState G k × FieldedCheckerboardStep) (Option E)
    (prodBitEncoding (checkerboardReplayStateBits G k) Step) (optionBitEncoding Ledger)

section Replay

variable {Context : Type} (contextBits : BitEncoding Context)

local notation "Seed" => Program Context (Option Runtime) contextBits (optionBitEncoding (RB))
local notation "Result" => optionBitEncoding (PaidBits)

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  (original : Program Context (FieldedEvenEdgefulInput R) contextBits (fieldedEvenEdgefulInputBits R))

end Replay

end SymPlGH.Record
