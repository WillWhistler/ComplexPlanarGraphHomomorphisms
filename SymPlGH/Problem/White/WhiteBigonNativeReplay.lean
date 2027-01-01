module

public import SymPlGH.Problem.White.WhiteBigonNativePaymentProgram
public import SymPlGH.Source.Numeric.NumericWhiteBigonParallelContacts
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Read each emitted white-bigon contact at its live old word

The same old dart address selects both its paid contact and
its stored signed word handle. The two new flags keep the
contact order on the original numbered host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.Source

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev N_whiteBigonNativeReplay := natBitEncoding
abbrev Contact_whiteBigonNativeReplay := numericSweptContactBits
abbrev Issued_whiteBigonNativeReplay := numericSweptIssuedContactBits
abbrev Map_whiteBigonNativeReplay := numericCheckerboardMapBits

local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k

/-- A directed original occurrence's signed word handle and
its three literal packet factors. -/
abbrev WhiteBigonWordBinding (G : Type) [CommGroup G] (k : ℕ) :=
  ℕ × WhiteBigonWordFactors G k

/-- The bit encoding of `WhiteBigonWordBinding G k`. -/
abbrev whiteBigonWordBindingBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (WhiteBigonWordBinding G k) :=
  prodBitEncoding N_whiteBigonNativeReplay (whiteBigonWordFactorsBits G k)

/-- One original request, its two new flags, and the exact
stored word and field payment of the emitted coupon. -/
abbrev WhiteBigonNativeReplayRow (G : Type) [CommGroup G] (k : ℕ) :=
  NumericSweptContact × (NumericSweptIssuedContact × Option (ℕ × ScalarLedger G k))

/-- The bit encoding of `WhiteBigonNativeReplayRow G k`. -/
abbrev whiteBigonNativeReplayRowBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (WhiteBigonNativeReplayRow G k) :=
  prodBitEncoding Contact_whiteBigonNativeReplay (prodBitEncoding Issued_whiteBigonNativeReplay (optionBitEncoding (prodBitEncoding N_whiteBigonNativeReplay (scalarLedgerBits G k))))

/-- The input of the native white-bigon replay: the numeric map, the emitted contacts and their
    word bindings. -/
abbrev WhiteBigonNativeReplayInput (G : Type) [CommGroup G] (k : ℕ) :=
  NumericCheckerboardMap × (List NumericSweptContact × List (WhiteBigonWordBinding G k))

/-- The bit encoding of `WhiteBigonNativeReplayInput G k`. -/
abbrev whiteBigonNativeReplayInputBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (WhiteBigonNativeReplayInput G k) :=
  prodBitEncoding Map_whiteBigonNativeReplay (prodBitEncoding (listBitEncoding Contact_whiteBigonNativeReplay) (listBitEncoding (whiteBigonWordBindingBits G k)))

local notation "Bindings" => listBitEncoding (whiteBigonWordBindingBits G k)
local notation "In" => whiteBigonNativeReplayInputBits G k
local notation "Row" => whiteBigonNativeReplayRowBits G k

def bindingPayment (mirror : E →* E) (left right : E) :
    Program (WhiteBigonWordBinding G k) (ℕ × E) (whiteBigonWordBindingBits G k) (prodBitEncoding N_whiteBigonNativeReplay Ledger) :=
  let factors := whiteBigonWordFactorsBits G k
  (projectFirst N_whiteBigonNativeReplay factors).fanout
    ((whiteBigonNativePaymentProgram mirror left right).comp (projectSecond N_whiteBigonNativeReplay factors))

def replayRow (mirror : E →* E) (left right : E) :
    Program (List (WhiteBigonWordBinding G k) × (NumericSweptContact × NumericSweptIssuedContact))
      (WhiteBigonNativeReplayRow G k) (prodBitEncoding Bindings (prodBitEncoding Contact_whiteBigonNativeReplay Issued_whiteBigonNativeReplay)) Row := by
  let physical := projectSecond Bindings (prodBitEncoding Contact_whiteBigonNativeReplay Issued_whiteBigonNativeReplay)
  let contact := (projectFirst Contact_whiteBigonNativeReplay Issued_whiteBigonNativeReplay).comp physical
  let request := (projectFirst N_whiteBigonNativeReplay (prodBitEncoding N_whiteBigonNativeReplay N_whiteBigonNativeReplay)).comp contact
  let flags := (projectSecond Contact_whiteBigonNativeReplay Issued_whiteBigonNativeReplay).comp physical
  let table := projectFirst Bindings (prodBitEncoding Contact_whiteBigonNativeReplay Issued_whiteBigonNativeReplay)
  let read := (selectOptionalFramedList (whiteBigonWordBindingBits G k)).comp (request.fanout table)
  let payment := (mapOptionProgram (bindingPayment mirror left right) (0,1,1,1)).comp read
  exact contact.fanout (flags.fanout payment)

@[simp] theorem replayRow_run (mirror : E →* E) (left right : E)
    (bindings : List (WhiteBigonWordBinding G k)) (contact : NumericSweptContact) (paid : NumericSweptIssuedContact) :
    (replayRow mirror left right).run (bindings,contact,paid) =
      (contact,paid,(bindings[contact.1]?).map (fun row =>
        (row.1,(whiteBigonNativePaymentProgram mirror left right).run row.2))) := by
  simp only [replayRow,Program.fanout_run,Program.comp_run,projectFirst_run,projectSecond_run,
    selectOptionalFramedList_run,mapOptionProgram_run]
  rfl

/-- Emit the original signed word and the paid flags at every
listed contact. The live map changes by the same fold of
numeric subdivisions. An absent live word is visible in the
output. -/
def whiteBigonNativeReplayProgram (mirror : E →* E) (left right : E) :
    Program (WhiteBigonNativeReplayInput G k) (List (WhiteBigonNativeReplayRow G k) × NumericCheckerboardMap)
      In (prodBitEncoding (listBitEncoding Row) Map_whiteBigonNativeReplay) := by
  let requests := listBitEncoding Contact_whiteBigonNativeReplay
  let ledger := listBitEncoding Issued_whiteBigonNativeReplay
  let before := projectFirst Map_whiteBigonNativeReplay (prodBitEncoding requests Bindings)
  let operands := projectSecond Map_whiteBigonNativeReplay (prodBitEncoding requests Bindings)
  let contacts := (projectFirst requests Bindings).comp operands
  let words := (projectSecond requests Bindings).comp operands
  let paid := numericWhiteBigonParallelContactProgram.comp (before.fanout contacts)
  let encoded := (projectFirst ledger Map_whiteBigonNativeReplay).comp paid
  let paired := (zipFramedListsWithDefault Contact_whiteBigonNativeReplay Issued_whiteBigonNativeReplay ((0,0),(0,0))).comp (contacts.fanout encoded)
  let rows := (retainedWordRow (replayRow mirror left right)).comp (words.fanout paired)
  exact rows.fanout ((projectSecond ledger Map_whiteBigonNativeReplay).comp paid)

end SymPlGH.Record
