module

public import SymPlGH.Problem.White.WhiteBigonContactClockProgram
public import SymPlGH.Problem.White.WhiteBigonCompactSuccessor
public import SymPlGH.Problem.White.WhiteBigonSuccessorDirections

/-!
# Run the white-bigon successor at the actual selected clock

The program reads the old bank rows, computes their contacts and
emits the compact strips with the updated directed carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured

abbrev Map_whiteBigonCompactAtClock := numericCheckerboardMapBits
abbrev WhiteBigonCompactAtClock.Labels := listBitEncoding labelOccurrenceBits
open WhiteBigonCompactAtClock
abbrev WhiteBigonCompactAtClock.Dirs := listBitEncoding boolBitEncoding
abbrev Word_whiteBigonCompactAtClock := whiteBigonWordDirectoryBits
abbrev Rims := whiteBigonOriginalBanksBits
abbrev WhiteBigonCompactAtClock.Banks := prodBitEncoding Map_whiteBigonCompactAtClock Rims
abbrev WhiteBigonCompactAtClock.Step := fieldedCheckerboardStepBits

/-- The input of the white-bigon successor at a clock: the numeric map with its original banks, and
    the addressed word with its rows. -/
abbrev WhiteBigonAtClockInput :=
  ((NumericCheckerboardMap × WhiteBigonOriginalBanks) × ((AddressedWord × List ℕ) × List LabelOccurrence)) ×
    FieldedCheckerboardStep

/-- The bit encoding of `WhiteBigonAtClockInput`. -/
abbrev whiteBigonAtClockInputBits : BitEncoding WhiteBigonAtClockInput :=
  prodBitEncoding (prodBitEncoding Banks (prodBitEncoding Word_whiteBigonCompactAtClock Labels)) Step

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits
      (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols)
    (prodBitEncoding natBitEncoding boolBitEncoding) (wordBlockRouteBits cols))

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Receipt" => whiteBigonNativeReplayRowBits G k
local notation "Owner" => ownerCornerRosterBits kindBits a w cols

/-- The tag-three receipt writer consumes the same packed state
and chronological row as the physical dispatcher. It computes the
ordered requests before returning the compact old-carrier successor. -/
def whiteBigonCompactAtClockProgram (col : Fin cols) (left_mirror right_mirror : E →* E) (left right : E)
    (menu : List (NativePassageFactors E)) :
    Program WhiteBigonAtClockInput
      (((List (WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)) × NumericCheckerboardMap) ×
        List ℕ) × List Bool)
      whiteBigonAtClockInputBits
      (prodBitEncoding
        (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding Receipt (optionBitEncoding Owner))) Map_whiteBigonCompactAtClock)
          (listBitEncoding natBitEncoding)) Dirs) := by
  let source := prodBitEncoding Banks (prodBitEncoding Word_whiteBigonCompactAtClock Labels)
  let state := projectFirst source Step
  let step := projectSecond source Step
  let old := (projectFirst Banks (prodBitEncoding Word_whiteBigonCompactAtClock Labels)).comp state
  let map := (projectFirst Map_whiteBigonCompactAtClock Rims).comp old
  let rims := (projectSecond Map_whiteBigonCompactAtClock Rims).comp old
  let flags := (projectFirst Dirs (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))).comp rims
  let mates := (projectSecond (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)).comp map
  let contacts := whiteBigonContactsAtClockProgram.comp (step.fanout (mates.fanout rims))
  let records := (projectSecond Banks (prodBitEncoding Word_whiteBigonCompactAtClock Labels)).comp state
  let words := (projectFirst Word_whiteBigonCompactAtClock Labels).comp records
  let labels := (projectSecond Word_whiteBigonCompactAtClock Labels).comp records
  let edit := (whiteBigonCompactSuccessorProgram kindBits kinds ports letter route col left_mirror right_mirror
      left right menu).comp
    ((map.fanout (contacts.fanout words)).fanout labels)
  exact edit.fanout (whiteBigonSuccessorDirectionsProgram.comp (flags.fanout contacts))

namespace FieldedCheckerboardCutRead

open SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization unitInterval

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

end FieldedCheckerboardCutRead

end SymPlGH.Record
