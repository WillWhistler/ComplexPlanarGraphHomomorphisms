module

public import SymPlGH.Problem.White.WhiteBigonOwnerStripRoster

/-!
# Serialize the paid white-bigon edit as compact owner strips

The contact emitter and the owner compiler read the same original
word table. Each new strip is indexed by one of the emitted gate
receipts, with both original physical arm names preserved.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols)
    (prodBitEncoding natBitEncoding boolBitEncoding) (wordBlockRouteBits cols))

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E
local notation "Receipt" => whiteBigonNativeReplayRowBits G k
local notation "Owner" => ownerCornerRosterBits kindBits a w cols
abbrev Map_whiteBigonCompactReplay := numericCheckerboardMapBits
abbrev WhiteBigonCompactReplay.Labels := listBitEncoding labelOccurrenceBits
open WhiteBigonCompactReplay
abbrev WhiteBigonCompactReplay.Contacts := listBitEncoding numericSweptContactBits
abbrev WordDirectory := whiteBigonWordDirectoryBits
abbrev WhiteBigonCompactReplay.Edit := whiteBigonNativeWordReplayBits
abbrev Input_whiteBigonCompactReplay := prodBitEncoding Edit Labels

/-- Emit an owner roster for each paid original occurrence and
the updated mates/rotations. The physical occurrence catalogue
is shared by all the strips in this particular edit. -/
def whiteBigonCompactReplayProgram (col : Fin cols) (left_mirror right_mirror : E →* E) (left right : E)
    (menu : List Factors) :
    Program ((NumericCheckerboardMap × (List NumericSweptContact × (AddressedWord × List ℕ))) × List LabelOccurrence)
      (List (WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)) × NumericCheckerboardMap)
      Input_whiteBigonCompactReplay (prodBitEncoding (listBitEncoding (prodBitEncoding Receipt (optionBitEncoding Owner))) Map_whiteBigonCompactReplay) := by
  let edit := projectFirst Edit Labels
  let live := (projectSecond Map_whiteBigonCompactReplay (prodBitEncoding Contacts WordDirectory)).comp edit
  let table := (projectSecond Contacts WordDirectory).comp live
  let words := (projectFirst addressedWordBits (listBitEncoding natBitEncoding)).comp table
  let corners := projectSecond Edit Labels
  let paid := (whiteBigonNativeReplayFromWordsProgram left_mirror right_mirror left right menu).comp edit
  let receipts := (projectFirst (listBitEncoding Receipt) Map_whiteBigonCompactReplay).comp paid
  let strips := (whiteBigonOwnerStripsProgram kindBits kinds ports letter route (G := G) (k := k) col).comp
    ((words.fanout corners).fanout receipts)
  exact strips.fanout ((projectSecond (listBitEncoding Receipt) Map_whiteBigonCompactReplay).comp paid)

end SymPlGH.Record
