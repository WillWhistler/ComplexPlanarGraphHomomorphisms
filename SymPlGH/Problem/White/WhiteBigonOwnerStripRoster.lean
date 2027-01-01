module

public import SymPlGH.Problem.White.WhiteBigonWordDirectory
public import SymPlGH.Problem.Native.NativeWordStripInstructions
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Bind each paid white-bigon strip to its physical owner roster

The original directed occurrence, the selected gate and both emitted
arms distinguish two placements of the same word handle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured

/-- The original contact, the paid arms and the whole-word address. -/
abbrev WhiteBigonStripBinding := NumericSweptContact × (NumericSweptIssuedContact × ℕ)

/-- The bit encoding of `WhiteBigonStripBinding`. -/
abbrev whiteBigonStripBindingBits : BitEncoding WhiteBigonStripBinding :=
  prodBitEncoding numericSweptContactBits (prodBitEncoding numericSweptIssuedContactBits natBitEncoding)

abbrev N_whiteBigonOwnerStripRoster := natBitEncoding
abbrev Site_whiteBigonOwnerStripRoster := prodBitEncoding numericSweptContactBits numericSweptIssuedContactBits
abbrev WhiteBigonOwnerStripRoster.Labels := listBitEncoding labelOccurrenceBits
open WhiteBigonOwnerStripRoster

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits (prodBitEncoding N_whiteBigonOwnerStripRoster (prodBitEncoding N_whiteBigonOwnerStripRoster boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols)
    (prodBitEncoding N_whiteBigonOwnerStripRoster boolBitEncoding) (wordBlockRouteBits cols))

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "Replay" => whiteBigonNativeReplayRowBits G k
local notation "Roster" => ownerCornerRosterBits kindBits a w cols
local notation "Read" => prodBitEncoding addressedWordBits Labels
local notation "Root" => ownerColumnBits cols
local notation "Strip" => prodBitEncoding (prodBitEncoding Site_whiteBigonOwnerStripRoster (prodBitEncoding N_whiteBigonOwnerStripRoster L)) Read
local notation "Input" => prodBitEncoding Read Replay

def whiteBigonFilledStripRosterProgram (col : Fin cols) :
    Program (((NumericSweptContact × NumericSweptIssuedContact) × (ℕ × E)) × (AddressedWord × List LabelOccurrence))
      (OwnerCornerRoster Kind a w cols) Strip Roster := by
  let signed := projectFirst (prodBitEncoding Site_whiteBigonOwnerStripRoster (prodBitEncoding N_whiteBigonOwnerStripRoster L)) Read
  let place := (projectFirst Site_whiteBigonOwnerStripRoster (prodBitEncoding N_whiteBigonOwnerStripRoster L)).comp signed
  let old := (projectFirst numericSweptContactBits numericSweptIssuedContactBits).comp place
  let issued := (projectSecond numericSweptContactBits numericSweptIssuedContactBits).comp place
  let handle := (projectFirst N_whiteBigonOwnerStripRoster L).comp ((projectSecond Site_whiteBigonOwnerStripRoster (prodBitEncoding N_whiteBigonOwnerStripRoster L)).comp signed)
  let binding := old.fanout (issued.fanout handle)
  let outside := projectSecond (prodBitEncoding Site_whiteBigonOwnerStripRoster (prodBitEncoding N_whiteBigonOwnerStripRoster L)) Read
  let words := (projectFirst addressedWordBits Labels).comp outside
  let corners := (projectSecond addressedWordBits Labels).comp outside
  let root := handle.fanout (constant Strip (finBitEncoding cols) col)
  let passes := addressedWordStripRosterProgram kindBits whiteBigonStripBindingBits kinds ports letter route
  exact corners.fanout (passes.comp (binding.fanout (words.fanout root)))

/-- Translate one emitted contact to the compact strip roster on the
same original word. A missing old operand has no paid owner strip. -/
def whiteBigonOwnerStripRosterProgram (col : Fin cols) : Program
    ((AddressedWord × List LabelOccurrence) × WhiteBigonNativeReplayRow G k)
    (Option (OwnerCornerRoster Kind a w cols)) Input (optionBitEncoding Roster) := by
  let raw := projectSecond Read Replay
  let selected := (projectSecond numericSweptIssuedContactBits (optionBitEncoding (prodBitEncoding N_whiteBigonOwnerStripRoster L))).comp
    ((projectSecond numericSweptContactBits (prodBitEncoding numericSweptIssuedContactBits
      (optionBitEncoding (prodBitEncoding N_whiteBigonOwnerStripRoster L)))).comp raw)
  let read := (optionGetD (prodBitEncoding N_whiteBigonOwnerStripRoster L) (0,1)).comp selected
  let old := (projectFirst numericSweptContactBits (prodBitEncoding numericSweptIssuedContactBits
    (optionBitEncoding (prodBitEncoding N_whiteBigonOwnerStripRoster L)))).comp raw
  let issued := (projectFirst numericSweptIssuedContactBits (optionBitEncoding (prodBitEncoding N_whiteBigonOwnerStripRoster L))).comp
    ((projectSecond numericSweptContactBits (prodBitEncoding numericSweptIssuedContactBits
      (optionBitEncoding (prodBitEncoding N_whiteBigonOwnerStripRoster L)))).comp raw)
  let request := ((old.fanout issued).fanout read).fanout (projectFirst Read Replay)
  let roster := (whiteBigonFilledStripRosterProgram kindBits kinds ports letter route col).comp request
  let emit := (optionSome Roster).comp roster
  exact (selectByBool (optionBitEncoding Roster)).comp
    (((optionIsSome (prodBitEncoding N_whiteBigonOwnerStripRoster L)).comp selected).fanout
      (emit.fanout (constant Input (optionBitEncoding Roster) none)))

/-- Retain the actual receipt alongside the strip so its coefficient
and both geometric arm names remain available to the owner. -/
def whiteBigonOwnerStripsProgram (col : Fin cols) : Program
    ((AddressedWord × List LabelOccurrence) × List (WhiteBigonNativeReplayRow G k))
    (List (WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)))
    (prodBitEncoding Read (listBitEncoding Replay))
    (listBitEncoding (prodBitEncoding Replay (optionBitEncoding Roster))) :=
  retainedWordRow ((projectSecond Read Replay).fanout (whiteBigonOwnerStripRosterProgram kindBits kinds ports letter route col))

end SymPlGH.Record
