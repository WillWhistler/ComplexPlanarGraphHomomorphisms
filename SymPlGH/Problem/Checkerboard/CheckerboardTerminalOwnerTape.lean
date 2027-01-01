module

public import SymPlGH.Problem.Checkerboard.CheckerboardOwnerRootReport
public import SymPlGH.Problem.Native.NativeOwnerRecordCompiler

/-!
# Bind the terminal owner tape to its original assignment chart

Each resolved root is an address in the same flattened ledger
program. Chart compilation and instruction binding are shared.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The terminal owner tape with its ledger bindings. -/
abbrev TerminalOwnerLedgerTape (Kind : Type) (a w : ℕ) :=
  (List (LedgerBinding Kind a w) × (ℕ × ℕ)) × (ℕ × List ℕ)

/-- The bit encoding of `TerminalOwnerLedgerTape Kind a w`. -/
abbrev terminalOwnerLedgerTapeBits {Kind : Type} (kindBits : BitEncoding Kind) (a w : ℕ) :
    BitEncoding (TerminalOwnerLedgerTape Kind a w) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding (ledgerBindingBits w a kindBits))
    (prodBitEncoding natBitEncoding natBitEncoding)) nativeOccurrenceChartBits

abbrev N_checkerboardTerminalOwnerTape := natBitEncoding
abbrev CheckerboardTerminalOwnerTape.J := prodBitEncoding N_checkerboardTerminalOwnerTape N_checkerboardTerminalOwnerTape
open CheckerboardTerminalOwnerTape
abbrev CheckerboardTerminalOwnerTape.Labels := listBitEncoding labelOccurrenceBits

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "Columns" => ownerColumnBits cols
local notation "Roots" => terminalOwnerRootsBits cols
local notation "Input" => prodBitEncoding Labels (prodBitEncoding (Registry) (Roots))
local notation "RegistryReply" => WordOwnerRegistry Kind a w cols × TerminalOwnerRoots cols
local notation
    "Rows" => listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => ownerCornerInstructionBits kindBits a w cols))
local notation "Bindings" => listBitEncoding (ledgerBindingBits w a kindBits)
local notation "Tape" => prodBitEncoding (Bindings) N_checkerboardTerminalOwnerTape
local notation "Output" => terminalOwnerLedgerTapeBits kindBits a w

attribute [local irreducible] ownerCornerRosterProgram ownerRecordSourceProgram

set_option maxRecDepth 2700 in
/-- Compile the original occurrence roster once and retain the
flat address of each terminal root in the resulting common tape. -/
def terminalOwnerLedgerTapeProgram (positive : 0 < cols) :
    Program (List LabelOccurrence × RegistryReply) (TerminalOwnerLedgerTape Kind a w) (Input) (Output) := by
  let entered := projectSecond Labels (prodBitEncoding (Registry) (Roots))
  let live := (projectFirst (Registry) (Roots)).comp entered
  let roots := (projectSecond (Registry) (Roots)).comp entered
  let rows := (projectSecond (listBitEncoding N_checkerboardTerminalOwnerTape) (Rows)).comp live
  let l := (projectFirst (Columns) (Columns)).comp roots
  let r := (projectSecond (Columns) (Columns)).comp roots
  let source := (ownerCornerRosterProgram kindBits).comp ((projectFirst Labels
    (prodBitEncoding (Registry) (Roots))).fanout (rows.fanout l))
  let bound := ownerRecordSourceProgram kindBits (Input) positive source
  let instructions := (projectFirst (Tape) nativeOccurrenceChartBits).comp bound
  let bindings := (projectFirst (Bindings) N_checkerboardTerminalOwnerTape).comp instructions
  let one := (projectSecond (Bindings) N_checkerboardTerminalOwnerTape).comp instructions
  let two := (ownerColumnAddressProgram cols).comp r
  let chart := (projectSecond (Tape) nativeOccurrenceChartBits).comp bound
  exact (bindings.fanout (one.fanout two)).fanout chart

/-- Pass either exact root to the single-root VM.
The two views use the identical assigned instruction tape. -/
def terminalOwnerLedgerRootViewProgram (shore : Bool) :
    Program (TerminalOwnerLedgerTape Kind a w) ((List (LedgerBinding Kind a w) × ℕ) × (ℕ × List ℕ))
      (Output) (prodBitEncoding (Tape) nativeOccurrenceChartBits) := by
  let head := projectFirst (prodBitEncoding (Bindings) J) nativeOccurrenceChartBits
  let bindings := (projectFirst (Bindings) J).comp head
  let root := (if shore then projectSecond N_checkerboardTerminalOwnerTape N_checkerboardTerminalOwnerTape else projectFirst N_checkerboardTerminalOwnerTape N_checkerboardTerminalOwnerTape).comp
    ((projectSecond (Bindings) J).comp head)
  exact (bindings.fanout root).fanout (projectSecond (prodBitEncoding (Bindings) J) nativeOccurrenceChartBits)

/-- Running `terminalOwnerLedgerRootViewProgram` on `out` returns `((out.1.1,if shore then
    out.1.2.2 else out.1.2.1),out.2)`. -/
@[simp] theorem terminalOwnerLedgerRootViewProgram_run (shore : Bool) (out : TerminalOwnerLedgerTape Kind a w) :
    (terminalOwnerLedgerRootViewProgram kindBits shore).run out =
      ((out.1.1,if shore then out.1.2.2 else out.1.2.1),out.2) := by
  cases shore <;> rfl

end SymPlGH.Record
