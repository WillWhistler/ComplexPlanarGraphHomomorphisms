module

public import SymPlGH.Problem.White.WhiteBigonCompactAtClock
public import SymPlGH.Problem.White.WhiteBigonHostRecipeAtClock
public import SymPlGH.Problem.Initial.InitialDegreeTwoHostRoster

/-!
# Install the emitted strips in the merged host

The ordered strip operands below are the very receipts returned
by the measured tag-three carrier edit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured

variable {Context Slot Kind : Type} {a w cols : ℕ} (contextBits : BitEncoding Context) (slotBits : BitEncoding Slot)
  (kindBits : BitEncoding Kind) (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits
      (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols)
    (prodBitEncoding natBitEncoding boolBitEncoding) (wordBlockRouteBits cols))
  (decode : Program (Context × ℕ) Slot (prodBitEncoding contextBits natBitEncoding) slotBits)

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "PaidStrip" => WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)
local notation "Carrier" => ((List PaidStrip × NumericCheckerboardMap) × List ℕ) × List Bool
local notation "Receipt" => whiteBigonNativeReplayRowBits G k
local notation "Owner" => ownerCornerRosterBits kindBits a w cols
local notation "StripBits" => prodBitEncoding Receipt (optionBitEncoding Owner)
abbrev Map_whiteBigonCompactHostAtClock := numericCheckerboardMapBits
abbrev WhiteBigonCompactHostAtClock.Names := listBitEncoding natBitEncoding
open WhiteBigonCompactHostAtClock
abbrev WhiteBigonCompactHostAtClock.Gaps := prodBitEncoding Names Names
abbrev WhiteBigonCompactHostAtClock.Dirs := listBitEncoding boolBitEncoding
abbrev WhiteBigonCompactHostAtClock.Step := fieldedCheckerboardStepBits
local notation
    "CarrierBits" => prodBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding StripBits) Map_whiteBigonCompactHostAtClock) Names) Dirs
local notation "Input" => prodBitEncoding whiteBigonAtClockInputBits (prodBitEncoding contextBits Gaps)

/-- Write the compact carrier state and use its issued paid strips
as the operands of the merged host at that same actual clock. -/
def whiteBigonCompactHostAtClockProgram (col : Fin cols) (side : Bool) (fallback : Slot)
    (left_mirror right_mirror : E →* E) (left right : E) (menu : List (NativePassageFactors E)) :
    Program (WhiteBigonAtClockInput × (Context × (List ℕ × List ℕ)))
      (Carrier × WhiteBigonHostRecipe Slot PaidStrip) Input
      (prodBitEncoding CarrierBits (whiteBigonHostRecipeBits slotBits StripBits)) := by
  let observed := projectFirst whiteBigonAtClockInputBits (prodBitEncoding contextBits Gaps)
  let step := (projectSecond _ Step).comp observed
  let resources := projectSecond whiteBigonAtClockInputBits (prodBitEncoding contextBits Gaps)
  let context := (projectFirst contextBits Gaps).comp resources
  let gaps := (projectSecond contextBits Gaps).comp resources
  let compiled := (whiteBigonCompactAtClockProgram kindBits kinds ports letter route col left_mirror right_mirror
      left right menu).comp
    observed
  let cut := (projectFirst (prodBitEncoding (prodBitEncoding (listBitEncoding StripBits) Map_whiteBigonCompactHostAtClock) Names) Dirs).comp compiled
  let edit := (projectFirst (prodBitEncoding (listBitEncoding StripBits) Map_whiteBigonCompactHostAtClock) Names).comp cut
  let strips := (projectFirst (listBitEncoding StripBits) Map_whiteBigonCompactHostAtClock).comp edit
  let host := (whiteBigonHostRecipeAtClockProgram contextBits slotBits StripBits decode side fallback).comp
    (step.fanout (context.fanout (gaps.fanout strips)))
  exact compiled.fanout host

namespace FieldedCheckerboardCutRead

open SymPlGH.Source.MapCode SymPlGH.Source.Permutation

end FieldedCheckerboardCutRead

/-- The ordinary host socket at its literal original flag. -/
def whiteBigonDegreeTwoSocketProgram :
    Program (ℕ × ℕ) DegreeTwoHostSlot (prodBitEncoding natBitEncoding natBitEncoding)
      (sumBitEncoding checkerboardSocketPairBits natBitEncoding) :=
  (sumInl checkerboardSocketPairBits natBitEncoding).comp checkerboardBlackSocketPairProgram

/-- Running `whiteBigonDegreeTwoSocketProgram` on `(negative,name)` returns `.inl
    (checkerboardBlackSocketPair negative name)`. -/
@[simp] theorem whiteBigonDegreeTwoSocketProgram_run (negative name : ℕ) :
    whiteBigonDegreeTwoSocketProgram.run (negative,name) = .inl (checkerboardBlackSocketPair negative name) := by
  simp [whiteBigonDegreeTwoSocketProgram]

end SymPlGH.Record
