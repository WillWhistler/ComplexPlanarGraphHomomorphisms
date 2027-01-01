module

public import SymPlGH.Problem.BlackBigon.BlackBigonPaidClock
public import SymPlGH.Problem.BlackLeaf.BlackLeafMeasuredBaseFanLedger

/-!
# Encoded state for the numbered checkerboard replay

The current roots and host banks share one addressed word. The
replay keeps the retired tip's original name and persistent word
handle together with its measured base corrections.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

/-- The archives of the replay state. -/
abbrev CheckerboardReplayArchives :=
  List (List ArchivedHostLocalInstruction) ×
    (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction))

/-- The hosts of the replay state. -/
abbrev CheckerboardReplayHosts :=
  (RootRoster × BoundHostState) × (CheckerboardReplayArchives × LiveHostSlotDirectory)

/-- The words of the replay state. -/
abbrev CheckerboardReplayWords := BlackBigonStackFanCarry × DecoderStripPaths

/-- The payment of a black leaf move. -/
abbrev BlackLeafReplayPayment (G : Type) [CommGroup G] (k : ℕ) :=
  (ℕ × ℕ) × List (Option (BlackBigonStackPaidFan G k))

/-- The selected live row, original grouped addresses, returned
fringe bindings, and literal terminal host with both COPY roots. -/
abbrev CheckerboardReplayTerminalReceipt := ℕ × ((ℕ × ℕ) × (List ℕ × List ArchivedHostToken))

/-- The paid loop and new decoder handles, with the exact bank key
from which the decoder's fixed field payment can be read. -/
abbrev CheckerboardReplayOpenFoldReceipt := (ℕ × ℕ) × (Bool × Option ℕ)

/-- The payment of a replay move, by kind. -/
abbrev CheckerboardReplayPayment (G : Type) [CommGroup G] (k : ℕ) :=
  BlackBigonStackFanLedgers G k ⊕
    (BlackLeafReplayPayment G k ⊕ (BlackBigonStackFanLedgers G k ⊕
      (CheckerboardReplayTerminalReceipt ⊕ (BlackBigonStackFanLedgers G k ⊕ CheckerboardReplayOpenFoldReceipt))))

namespace CheckerboardReplayPayment

variable {G : Type} [CommGroup G] {k : ℕ}

/-- The payment of a black bigon move. -/
abbrev blackBigon (prices : BlackBigonStackFanLedgers G k) : CheckerboardReplayPayment G k := .inl prices
/-- The payment of a black leaf move. -/
abbrev blackLeaf (payment : BlackLeafReplayPayment G k) : CheckerboardReplayPayment G k := .inr (.inl payment)
/-- The payment of a degree-two move. -/
abbrev degreeTwo (prices : BlackBigonStackFanLedgers G k) : CheckerboardReplayPayment G k := .inr (.inr (.inl prices))
/-- The payment of a closed fold. -/
abbrev closedFold (receipt : CheckerboardReplayTerminalReceipt) : CheckerboardReplayPayment G k :=
  .inr (.inr (.inr (.inl receipt)))

/-- The payment of a white bigon move. -/
abbrev whiteBigon (prices : BlackBigonStackFanLedgers G k) : CheckerboardReplayPayment G k :=
  .inr (.inr (.inr (.inr (.inl prices))))

/-- The payment of an open fold. -/
abbrev openFold (receipt : CheckerboardReplayOpenFoldReceipt) : CheckerboardReplayPayment G k :=
  .inr (.inr (.inr (.inr (.inr receipt))))

end CheckerboardReplayPayment

/-- Static socket offset and empty handle, current host and word
banks, then the paid receipts in their chronological order. -/
abbrev CheckerboardReplayState (G : Type) [CommGroup G] (k : ℕ) :=
  (ℕ × ℕ) × (CheckerboardReplayHosts × (CheckerboardReplayWords × List (CheckerboardReplayPayment G k)))

/-- The bit encoding of `CheckerboardReplayArchives`. -/
abbrev checkerboardReplayArchivesBits : BitEncoding CheckerboardReplayArchives :=
  let raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
  let rows := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
  prodBitEncoding raw (prodBitEncoding rows rows)

/-- The bit encoding of `CheckerboardReplayHosts`. -/
abbrev checkerboardReplayHostsBits : BitEncoding CheckerboardReplayHosts :=
  prodBitEncoding (prodBitEncoding rootRosterBits boundHostStateBits)
    (prodBitEncoding checkerboardReplayArchivesBits liveHostSlotDirectoryBits)

/-- The bit encoding of `CheckerboardReplayWords`, as pairs of `blackBigonStackFanCarryBits` and
    `decoderStripPathsBits`. -/
abbrev checkerboardReplayWordsBits : BitEncoding CheckerboardReplayWords :=
  prodBitEncoding blackBigonStackFanCarryBits decoderStripPathsBits

/-- The bit encoding of `BlackLeafReplayPayment G k`. -/
abbrev blackLeafReplayPaymentBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (BlackLeafReplayPayment G k) :=
  prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (blackBigonStackPaidFanBits G k)))

/-- The bit encoding of `CheckerboardReplayTerminalReceipt`. -/
abbrev checkerboardReplayTerminalReceiptBits : BitEncoding CheckerboardReplayTerminalReceipt :=
  let names := listBitEncoding natBitEncoding
  prodBitEncoding natBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
    (prodBitEncoding names (listBitEncoding archivedHostTokenBits)))

/-- The bit encoding of `CheckerboardReplayOpenFoldReceipt`. -/
abbrev checkerboardReplayOpenFoldReceiptBits : BitEncoding CheckerboardReplayOpenFoldReceipt :=
  prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
    (prodBitEncoding boolBitEncoding (optionBitEncoding natBitEncoding))

abbrev replayFoldReceiptsBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  sumBitEncoding checkerboardReplayTerminalReceiptBits
    (sumBitEncoding (blackBigonStackFanLedgersBits G k) checkerboardReplayOpenFoldReceiptBits)

/-- The bit encoding of `CheckerboardReplayPayment G k`. -/
abbrev checkerboardReplayPaymentBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (CheckerboardReplayPayment G k) :=
  let fans := blackBigonStackFanLedgersBits G k
  sumBitEncoding fans (sumBitEncoding (blackLeafReplayPaymentBits G k) (sumBitEncoding fans (replayFoldReceiptsBits G k)))

/-- The bit encoding of `CheckerboardReplayState G k`. -/
abbrev checkerboardReplayStateBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (CheckerboardReplayState G k) :=
  prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
    (prodBitEncoding checkerboardReplayHostsBits
      (prodBitEncoding checkerboardReplayWordsBits (listBitEncoding (checkerboardReplayPaymentBits G k))))

section PaymentWriters

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev Bigon := blackBigonStackFanLedgersBits G k
abbrev CheckerboardCheckerboardReplayState.Leaf := blackLeafReplayPaymentBits G k
open CheckerboardCheckerboardReplayState
local notation "Closing" => replayFoldReceiptsBits G k
abbrev CheckerboardCheckerboardReplayState.Fold := checkerboardReplayTerminalReceiptBits
abbrev OpenFold := checkerboardReplayOpenFoldReceiptBits
local notation "White" => sumBitEncoding Bigon OpenFold

/-- Store the two paid fans in their branch of the shared receipt. -/
def checkerboardReplayBlackBigonPaymentProgram :
    Program (BlackBigonStackFanLedgers G k) (CheckerboardReplayPayment G k)
      Bigon (checkerboardReplayPaymentBits G k) :=
  sumInl Bigon (sumBitEncoding Leaf (sumBitEncoding Bigon Closing))

/-- The program wraps black bigon prices as the payment `CheckerboardReplayPayment.blackBigon
    prices`. -/
@[simp] theorem checkerboardReplayBlackBigonPaymentProgram_run (prices : BlackBigonStackFanLedgers G k) :
    checkerboardReplayBlackBigonPaymentProgram.run prices = CheckerboardReplayPayment.blackBigon prices := by
  simp only [checkerboardReplayBlackBigonPaymentProgram,sumInl_run]

/-- Store the named retired tip and the surviving fan's prices. -/
def checkerboardReplayBlackLeafPaymentProgram :
    Program (BlackLeafReplayPayment G k) (CheckerboardReplayPayment G k)
      Leaf (checkerboardReplayPaymentBits G k) :=
  (sumInr Bigon (sumBitEncoding Leaf (sumBitEncoding Bigon Closing))).comp
    (sumInl Leaf (sumBitEncoding Bigon Closing))

/-- The program wraps a black leaf replay payment as `CheckerboardReplayPayment.blackLeaf payment`. -/
@[simp] theorem checkerboardReplayBlackLeafPaymentProgram_run (payment : BlackLeafReplayPayment G k) :
    checkerboardReplayBlackLeafPaymentProgram.run payment = CheckerboardReplayPayment.blackLeaf payment := by
  simp only [checkerboardReplayBlackLeafPaymentProgram,Program.comp_run,sumInl_run,sumInr_run]

/-- Store the two endpoint fan prices at their M2 receipt. -/
def checkerboardReplayDegreeTwoPaymentProgram :
    Program (BlackBigonStackFanLedgers G k) (CheckerboardReplayPayment G k)
      Bigon (checkerboardReplayPaymentBits G k) :=
  ((sumInr Bigon (sumBitEncoding Leaf (sumBitEncoding Bigon Closing))).comp
    (sumInr Leaf (sumBitEncoding Bigon Closing))).comp (sumInl Bigon Closing)

/-- The program wraps degree-two prices as the payment `CheckerboardReplayPayment.degreeTwo
    prices`. -/
@[simp] theorem checkerboardReplayDegreeTwoPaymentProgram_run (prices : BlackBigonStackFanLedgers G k) :
    checkerboardReplayDegreeTwoPaymentProgram.run prices = CheckerboardReplayPayment.degreeTwo prices := by
  simp only [checkerboardReplayDegreeTwoPaymentProgram,Program.comp_run,sumInl_run,sumInr_run]

/-- Store the literal closed fold that the terminal evaluator reads. -/
def checkerboardReplayClosedFoldPaymentProgram :
    Program CheckerboardReplayTerminalReceipt (CheckerboardReplayPayment G k)
      Fold (checkerboardReplayPaymentBits G k) :=
  (((sumInr Bigon (sumBitEncoding Leaf (sumBitEncoding Bigon Closing))).comp
    (sumInr Leaf (sumBitEncoding Bigon Closing))).comp (sumInr Bigon Closing)).comp (sumInl Fold White)

/-- The program wraps a terminal receipt as the payment `CheckerboardReplayPayment.closedFold
    receipt`. -/
@[simp] theorem checkerboardReplayClosedFoldPaymentProgram_run (receipt : CheckerboardReplayTerminalReceipt) :
    (checkerboardReplayClosedFoldPaymentProgram (G := G) (k := k)).run receipt = CheckerboardReplayPayment.closedFold receipt := by
  simp only [checkerboardReplayClosedFoldPaymentProgram,Program.comp_run,sumInl_run,sumInr_run]

/-- Store both unfolded white fan payments in their original order. -/
def checkerboardReplayWhiteBigonPaymentProgram :
    Program (BlackBigonStackFanLedgers G k) (CheckerboardReplayPayment G k)
      Bigon (checkerboardReplayPaymentBits G k) :=
  ((((sumInr Bigon (sumBitEncoding Leaf (sumBitEncoding Bigon Closing))).comp
    (sumInr Leaf (sumBitEncoding Bigon Closing))).comp (sumInr Bigon Closing)).comp
    (sumInr Fold White)).comp (sumInl Bigon OpenFold)

/-- Running `checkerboardReplayWhiteBigonPaymentProgram` on `prices` returns
    `CheckerboardReplayPayment.whiteBigon prices`. -/
@[simp] theorem checkerboardReplayWhiteBigonPaymentProgram_run (prices : BlackBigonStackFanLedgers G k) :
    checkerboardReplayWhiteBigonPaymentProgram.run prices = CheckerboardReplayPayment.whiteBigon prices := by
  simp only [checkerboardReplayWhiteBigonPaymentProgram,Program.comp_run,sumInl_run,sumInr_run]

/-- Store the emitted folded decoder at the numbered loop. -/
def checkerboardReplayOpenFoldPaymentProgram :
    Program CheckerboardReplayOpenFoldReceipt (CheckerboardReplayPayment G k)
      OpenFold (checkerboardReplayPaymentBits G k) :=
  ((((sumInr Bigon (sumBitEncoding Leaf (sumBitEncoding Bigon Closing))).comp
    (sumInr Leaf (sumBitEncoding Bigon Closing))).comp (sumInr Bigon Closing)).comp
    (sumInr Fold White)).comp (sumInr Bigon OpenFold)

/-- The program wraps an open fold receipt as the payment `CheckerboardReplayPayment.openFold
    receipt`. -/
@[simp] theorem checkerboardReplayOpenFoldPaymentProgram_run (receipt : CheckerboardReplayOpenFoldReceipt) :
    (checkerboardReplayOpenFoldPaymentProgram (G := G) (k := k)).run receipt =
      CheckerboardReplayPayment.openFold receipt := by
  simp only [checkerboardReplayOpenFoldPaymentProgram,Program.comp_run,sumInr_run]

end PaymentWriters

namespace CheckerboardReplayState

variable {G : Type} [CommGroup G] {k : ℕ} (state : CheckerboardReplayState G k)

/-- The negative offset of the state. -/
abbrev negativeOffset : ℕ := state.1.1
/-- The empty handle of the state. -/
abbrev emptyHandle : ℕ := state.1.2
/-- The root roster of the state. -/
abbrev roots : RootRoster := state.2.1.1.1
/-- The bound hosts of the state. -/
abbrev boundHosts : BoundHostState := state.2.1.1.2
/-- The raw archive of the state. -/
abbrev rawArchive : List (List ArchivedHostLocalInstruction) := state.2.1.2.1.1
/-- The projected archive of the state. -/
abbrev projectedArchive : List (List ProjectedHostLocalInstruction) := state.2.1.2.1.2.1
/-- The live projected rows of the state. -/
abbrev liveProjected : List (List ProjectedHostLocalInstruction) := state.2.1.2.1.2.2
/-- The slot layouts of the state. -/
abbrev layouts : LiveHostSlotDirectory := state.2.1.2.2
/-- The fan carry of the state. -/
abbrev carry : BlackBigonStackFanCarry := state.2.2.1.1
/-- The outer decoder paths of the state. -/
abbrev outer : DecoderStripPaths := state.2.2.1.2
/-- The payments of the state. -/
abbrev payments : List (CheckerboardReplayPayment G k) := state.2.2.2

/-- The grouped word state. -/
abbrev words : GroupedWordState := (state.carry.1.1,state.emptyHandle)
/-- The corners of the state. -/
abbrev corners : List ℕ := state.carry.1.2
/-- The registry of the state. -/
abbrev registry : List ℕ := state.carry.2.2
/-- The two decoder paths of the state. -/
abbrev paths : DecoderStripPaths × DecoderStripPaths := (state.carry.2.1,state.outer)

end CheckerboardReplayState

end SymPlGH.Record
