module

public import SymPlGH.Problem.White.WhiteBigonCompactReplay
public import SymPlGH.Problem.Chronological.ChronologicalCutWordDirectory
public import SymPlGH.Source.Numeric.NumericWhiteBigonParallelContacts
public import SymPlGH.Source.Numeric.NumericSweptContactBook
/-!
# Return the compact strips with their live successor word directory

The existing literal word instructions are retained. The new directed
flags point to the same folded old word handles.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured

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
abbrev Map_whiteBigonCompactSuccessor := numericCheckerboardMapBits
abbrev WhiteBigonCompactSuccessor.Labels := listBitEncoding labelOccurrenceBits
open WhiteBigonCompactSuccessor
abbrev WhiteBigonCompactSuccessor.Contacts := listBitEncoding numericSweptContactBits
abbrev Edit_whiteBigonCompactSuccessor := whiteBigonNativeWordReplayBits
abbrev Addresses_whiteBigonCompactSuccessor := listBitEncoding natBitEncoding

/-- Emit the compact tag-three edit and keep the live word directory
on the same paid mate and rotation rows. -/
def whiteBigonCompactSuccessorProgram (col : Fin cols) (left_mirror right_mirror : E →* E) (left right : E)
    (menu : List (NativePassageFactors E)) :
    Program ((NumericCheckerboardMap × (List NumericSweptContact × (AddressedWord × List ℕ))) × List LabelOccurrence)
      ((List (WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)) × NumericCheckerboardMap) ×
          List ℕ)
      (prodBitEncoding Edit_whiteBigonCompactSuccessor Labels)
      (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding Receipt (optionBitEncoding Owner))) Map_whiteBigonCompactSuccessor)
          Addresses_whiteBigonCompactSuccessor) := by
  let selected := projectFirst Edit_whiteBigonCompactSuccessor Labels
  let current := (projectFirst Map_whiteBigonCompactSuccessor (prodBitEncoding Contacts whiteBigonWordDirectoryBits)).comp selected
  let input := (projectSecond Map_whiteBigonCompactSuccessor (prodBitEncoding Contacts whiteBigonWordDirectoryBits)).comp selected
  let contacts := (projectFirst Contacts whiteBigonWordDirectoryBits).comp input
  let names := (projectSecond addressedWordBits Addresses_whiteBigonCompactSuccessor).comp
    ((projectSecond Contacts whiteBigonWordDirectoryBits).comp input)
  let edit := whiteBigonCompactReplayProgram kindBits kinds ports letter route col left_mirror right_mirror left right menu
  exact edit.fanout (whiteBigonSuccessorWordDirectoryProgram.comp (current.fanout (contacts.fanout names)))

open SymPlGH.Source.MapCode PlanarHom MultiGraph Kasteleyn PlanarityLRRealization

end SymPlGH.Record
