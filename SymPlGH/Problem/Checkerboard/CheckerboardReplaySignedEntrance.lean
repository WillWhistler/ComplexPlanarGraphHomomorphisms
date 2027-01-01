module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplaySeed
public import SymPlGH.Problem.Initial.InitialNativeWireDirectory
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Install the original signed words in the frame's clock-zero state
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] {k : ℕ}

/-- Change the tape while keeping the original roots, host rows,
corner addresses, paths and payment ledger. -/
def CheckerboardReplayState.withTape (s : CheckerboardReplayState G k) (tape : AddressedWord) :
    CheckerboardReplayState G k :=
  (s.1,(s.2.1,((((tape,s.2.2.1.1.1.2),s.2.2.1.1.2),s.2.2.1.2),s.2.2.2)))

variable [Fintype (CommGroup.torsion G)]

/-- The bit encoding of the replay state. -/
abbrev checkerboardReplaySignedStateBits := checkerboardReplayStateBits G k
abbrev W_checkerboardReplaySignedEntrance := addressedWordBits
abbrev B_checkerboardReplaySignedEntrance := prodBitEncoding decoderStripPathsBits (listBitEncoding natBitEncoding)
abbrev CW := prodBitEncoding W_checkerboardReplaySignedEntrance (listBitEncoding natBitEncoding)
abbrev CheckerboardReplaySignedEntrance.Carry := prodBitEncoding CW B_checkerboardReplaySignedEntrance
open CheckerboardReplaySignedEntrance
abbrev CheckerboardReplaySignedEntrance.Host := checkerboardReplayHostsBits
abbrev Words_checkerboardReplaySignedEntrance := checkerboardReplayWordsBits
/-- Helper `Paid` of this file. -/
abbrev checkerboardReplaySignedEntrancePaid := listBitEncoding (checkerboardReplayPaymentBits G k)
abbrev CheckerboardReplaySignedEntrance.Static := prodBitEncoding natBitEncoding natBitEncoding
local notation "Enc" => checkerboardReplaySignedStateBits (G := G) (k := k)
local notation "Pmt" => checkerboardReplaySignedEntrancePaid (G := G) (k := k)

/-- The polynomial-time program sending `(s,tape)` to `s.withTape tape`. -/
def checkerboardReplayWithTapeProgram : Program (CheckerboardReplayState G k × AddressedWord)
    (CheckerboardReplayState G k) (prodBitEncoding (Enc) W_checkerboardReplaySignedEntrance) (Enc) := by
  let old := projectFirst (Enc) W_checkerboardReplaySignedEntrance
  let tape := projectSecond (Enc) W_checkerboardReplaySignedEntrance
  let static := (projectFirst Static (prodBitEncoding Host (prodBitEncoding Words_checkerboardReplaySignedEntrance (Pmt)))).comp old
  let active := (projectSecond Static (prodBitEncoding Host (prodBitEncoding Words_checkerboardReplaySignedEntrance (Pmt)))).comp old
  let hosts := (projectFirst Host (prodBitEncoding Words_checkerboardReplaySignedEntrance (Pmt))).comp active
  let rest := (projectSecond Host (prodBitEncoding Words_checkerboardReplaySignedEntrance (Pmt))).comp active
  let payment := (projectSecond Words_checkerboardReplaySignedEntrance (Pmt)).comp rest
  let words := (projectFirst Words_checkerboardReplaySignedEntrance (Pmt)).comp rest
  let carry := (projectFirst Carry decoderStripPathsBits).comp words
  let paths := (projectSecond Carry decoderStripPathsBits).comp words
  let others := (projectSecond CW B_checkerboardReplaySignedEntrance).comp carry
  let corner := (projectSecond W_checkerboardReplaySignedEntrance (listBitEncoding natBitEncoding)).comp ((projectFirst CW B_checkerboardReplaySignedEntrance).comp carry)
  let newCarry := (tape.fanout corner).fanout others
  exact static.fanout (hosts.fanout ((newCarry.fanout paths).fanout payment))

/-- Running `checkerboardReplayWithTapeProgram` on `(s,tape)` returns `s.withTape tape`. -/
@[simp] theorem checkerboardReplayWithTapeProgram_run (s : CheckerboardReplayState G k) (tape : AddressedWord) :
    checkerboardReplayWithTapeProgram.run (s,tape) = s.withTape tape := by
  simp only [checkerboardReplayWithTapeProgram,CheckerboardReplayState.withTape,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev I := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev N := natBitEncoding
private abbrev Handles := listBitEncoding N
private abbrev Darts := listBitEncoding (prodBitEncoding N boolBitEncoding)
local notation "SOpt" => optionBitEncoding (Enc)

end SymPlGH.Record
