module

public import SymPlGH.Problem.White.WhiteBigonHostRecipeAtClock
public import SymPlGH.Problem.Numbered.NumberedWhiteBigonOpenTrace
public import SymPlGH.Problem.White.WhiteBigonWordsAtMeasuredRim
public import SymPlGH.Problem.White.WhiteBigonWholeBankPayment
public import SymPlGH.Problem.White.WhiteBigonStripRegistry

/-!
# Put the grouped incoming bank at the original host gap

The same word tape names both directed banks. The new strip
keeps the grouped incoming word, its compact field unit and
both symbolic boundary names. It wraps the exact intervening
part of the selected original host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_whiteBigonWholeBankAtClock := natBitEncoding
abbrev W_whiteBigonWholeBankAtClock := addressedWordBits
abbrev WhiteBigonWholeBankAtClock.Names := listBitEncoding N_whiteBigonWholeBankAtClock
open WhiteBigonWholeBankAtClock
abbrev Pair_whiteBigonWholeBankAtClock := prodBitEncoding N_whiteBigonWholeBankAtClock N_whiteBigonWholeBankAtClock
abbrev WhiteBigonWholeBankAtClock.Step := fieldedCheckerboardStepBits
abbrev WhiteBigonWholeBankAtClock.Slot := boundHostSlotBits
abbrev WhiteBigonWholeBankAtClock.BankBits := prodBitEncoding W_whiteBigonWholeBankAtClock Pair_whiteBigonWholeBankAtClock

/-- The input of the rim word read: the addressed word with its handle and banks, and the rim rows. -/
abbrev WhiteBigonRimWordInput :=
  ((AddressedWord × ℕ) × (List ℕ × List ℕ)) × ((ℕ × ℕ) × List (List ℕ))

/-- The bit encoding of `WhiteBigonRimWordInput`. -/
abbrev whiteBigonRimWordInputBits : BitEncoding WhiteBigonRimWordInput :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding W_whiteBigonWholeBankAtClock N_whiteBigonWholeBankAtClock) (prodBitEncoding Names Names))
    (prodBitEncoding Pair_whiteBigonWholeBankAtClock (listBitEncoding Names))

/-- The input of the whole-bank step at a clock: the fielded step with its context, the rim word
    input and the entries. -/
abbrev WhiteBigonWholeBankAtClockInput (Context Mark Entry : Type) :=
  (FieldedCheckerboardStep × (Context × (ℕ × ℕ))) × (WhiteBigonRimWordInput × (List Entry × (Mark × Mark)))

variable {Context Mark Entry : Type} (ctx : BitEncoding Context) (markBits : BitEncoding Mark)
    (entryBits : BitEncoding Entry)

/-- The bit encoding of `WhiteBigonWholeBankAtClockInput Context Mark Entry`. -/
abbrev whiteBigonWholeBankAtClockInputBits : BitEncoding (WhiteBigonWholeBankAtClockInput Context Mark Entry) :=
  prodBitEncoding (prodBitEncoding Step (prodBitEncoding ctx Pair_whiteBigonWholeBankAtClock))
    (prodBitEncoding whiteBigonRimWordInputBits (prodBitEncoding (listBitEncoding entryBits)
        (prodBitEncoding markBits markBits)))

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The bit encoding of `ℕ × ScalarLedger G k`. -/
abbrev whiteBigonWholeBankReceiptBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (ℕ × ScalarLedger G k) := prodBitEncoding N_whiteBigonWholeBankAtClock (scalarLedgerBits G k)

local notation "E" => ScalarLedger G k
local notation "Strip" => whiteBigonWholeBankReceiptBits G k
local notation "Named" => registeredWhiteBigonStripBits Strip markBits
local notation "Registry" => listBitEncoding entryBits
local notation "Marks" => prodBitEncoding markBits markBits
local notation "Original" => prodBitEncoding Step (prodBitEncoding ctx Pair_whiteBigonWholeBankAtClock)
local notation "Rim" => whiteBigonRimWordInputBits
local notation "Payload" => prodBitEncoding Rim (prodBitEncoding Registry Marks)
local notation "Edges" => listBitEncoding Marks
local notation "Recipe" => whiteBigonHostRecipeBits Slot Strip
local notation "RegisteredRecipe" => whiteBigonHostRecipeBits Slot Named
local notation "Input" => whiteBigonWholeBankAtClockInputBits ctx markBits entryBits

variable (decode : Program (Context × ℕ) BoundHostSlot (prodBitEncoding ctx N_whiteBigonWholeBankAtClock) Slot)

variable (store : Program (WhiteBigonStripRegistryRow (ℕ × ScalarLedger G k) Mark) Entry
    (whiteBigonStripRegistryRowBits (whiteBigonWholeBankReceiptBits G k) markBits) entryBits)

/-- Compile one registered recipe on the grouped incoming bank
at the original chronological pair of host gaps. The two
symbolic marks are copied from the measured placement. -/
def whiteBigonWholeBankAtClockProgram
    (store : Program (WhiteBigonStripRegistryRow (ℕ × E) Mark) Entry
      (whiteBigonStripRegistryRowBits Strip markBits) entryBits)
    (side : Bool) (fallback : BoundHostSlot)
    (left_mirror right_mirror : E →* E) (left right : E) (menu : List (NativePassageFactors E)) :
    Program (WhiteBigonWholeBankAtClockInput Context Mark Entry)
      ((AddressedWord × (ℕ × ℕ)) × (List Entry × WhiteBigonHostRecipe BoundHostSlot
          (RegisteredWhiteBigonStrip (ℕ × E) Mark)))
      Input (prodBitEncoding BankBits (prodBitEncoding Registry RegisteredRecipe)) :=
  let before := projectFirst Original Payload
  let step := (projectFirst Step (prodBitEncoding ctx Pair_whiteBigonWholeBankAtClock)).comp before
  let whereAt := (projectSecond Step (prodBitEncoding ctx Pair_whiteBigonWholeBankAtClock)).comp before
  let context := (projectFirst ctx Pair_whiteBigonWholeBankAtClock).comp whereAt
  let gaps := (projectSecond ctx Pair_whiteBigonWholeBankAtClock).comp whereAt
  let old := projectSecond Original Payload
  let rim := (projectFirst Rim (prodBitEncoding Registry Marks)).comp old
  let existing := (projectSecond Rim (prodBitEncoding Registry Marks)).comp old
  let banks : Program (WhiteBigonWholeBankAtClockInput Context Mark Entry) (AddressedWord × (ℕ × ℕ)) Input BankBits :=
    whiteBigonWordsAtMeasuredRimProgram.comp rim
  let words := (projectFirst W_whiteBigonWholeBankAtClock Pair_whiteBigonWholeBankAtClock).comp banks
  let incoming := (projectFirst N_whiteBigonWholeBankAtClock N_whiteBigonWholeBankAtClock).comp ((projectSecond W_whiteBigonWholeBankAtClock Pair_whiteBigonWholeBankAtClock).comp banks)
  let payment := (whiteBigonWholeBankPaymentProgram left_mirror right_mirror left right menu).comp (words.fanout incoming)
  let strip := (singletonFramedList Strip).comp (incoming.fanout payment)
  let leftGap := (singletonFramedList N_whiteBigonWholeBankAtClock).comp ((projectFirst N_whiteBigonWholeBankAtClock N_whiteBigonWholeBankAtClock).comp gaps)
  let rightGap := (singletonFramedList N_whiteBigonWholeBankAtClock).comp ((projectSecond N_whiteBigonWholeBankAtClock N_whiteBigonWholeBankAtClock).comp gaps)
  let recipe := (whiteBigonHostRecipeAtClockProgram ctx Slot Strip decode side fallback).comp
    (step.fanout (context.fanout ((leftGap.fanout rightGap).fanout strip)))
  let registry := (projectFirst Registry Marks).comp existing
  let endpoints := (singletonFramedList Marks).comp ((projectSecond Registry Marks).comp existing)
  let named := (whiteBigonRegisterStripsProgram Slot Strip markBits entryBits store).comp
    ((registry.fanout endpoints).fanout recipe)
  banks.fanout named

attribute [local irreducible] whiteBigonWordsAtMeasuredRimProgram whiteBigonHostRecipeAtClockProgram
    whiteBigonRegisterStripsProgram

end SymPlGH.Record
