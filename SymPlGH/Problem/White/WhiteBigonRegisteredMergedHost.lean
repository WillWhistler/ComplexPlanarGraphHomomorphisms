module

public import SymPlGH.Problem.White.WhiteBigonRegisteredArchiveRead
public import SymPlGH.Problem.White.WhiteBigonMergedArchiveRead

/-!
# Open the joined host at the original white-bigon clock

The last row of the returned state opens to the exact tree of
its registered recipe. Every owner lookup uses the same saved
physical tree as the costed archive reader.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.Complexity.Structured

abbrev N_whiteBigonRegisteredMergedHost := natBitEncoding

variable {Context Kind : Type} {a w cols : ℕ} (ctx : BitEncoding Context) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits (prodBitEncoding N_whiteBigonRegisteredMergedHost (prodBitEncoding N_whiteBigonRegisteredMergedHost boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding N_whiteBigonRegisteredMergedHost boolBitEncoding) (wordBlockRouteBits cols))
  (decode : Program (Context × ℕ) BoundHostSlot (prodBitEncoding ctx N_whiteBigonRegisteredMergedHost) boundHostSlotBits)

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Coordinate Entry : Type} (coordinateBits : BitEncoding Coordinate) (entryBits : BitEncoding Entry)

local notation "E" => ScalarLedger G k
local notation "Owner" => ownerCornerRosterBits kindBits a w cols
local notation "Strip" => WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)
local notation "StripBits" => prodBitEncoding (whiteBigonNativeReplayRowBits G k) (optionBitEncoding Owner)
local notation "Registered" => registeredWhiteBigonStripBits StripBits coordinateBits

attribute [local irreducible] whiteBigonCompactHostAtClockProgram whiteBigonBoundHostStateProgram
  whiteBigonRegisteredReplayProgram whiteBigonRegisterStripsProgram whiteBigonPlacedArchiveOwners

end SymPlGH.Record
