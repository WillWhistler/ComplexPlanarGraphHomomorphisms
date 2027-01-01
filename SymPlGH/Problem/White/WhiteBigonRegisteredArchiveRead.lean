module

public import SymPlGH.Problem.White.WhiteBigonRegisteredReplay
public import SymPlGH.Problem.White.WhiteBigonArchivePhysicalTrees

/-!
# Preserve the physical archive under the registered white-bigon move

The measured original slots and the freshly registered unary
addresses determine the owner trees. The mixed archive reader
uses the same tape, occupancy directory and prior owner trees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.Complexity.Structured

abbrev N_whiteBigonRegisteredArchiveRead := natBitEncoding

variable {Context Kind : Type} {a w cols : ℕ} (ctx : BitEncoding Context) (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (letter : Program (WhiteBigonStripBinding × ℕ × (ℕ × Bool)) (Fin cols → Kind × (Fin a → Option CornerAddress))
    (prodBitEncoding whiteBigonStripBindingBits (prodBitEncoding N_whiteBigonRegisteredArchiveRead (prodBitEncoding N_whiteBigonRegisteredArchiveRead boolBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin cols => prodBitEncoding kindBits
      (finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)))))
  (route : Program (ℕ × Bool) (WordBlockRoute cols) (prodBitEncoding N_whiteBigonRegisteredArchiveRead boolBitEncoding) (wordBlockRouteBits cols))
  (decode : Program (Context × ℕ) BoundHostSlot (prodBitEncoding ctx N_whiteBigonRegisteredArchiveRead) boundHostSlotBits)

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Owner" => ownerCornerRosterBits kindBits a w cols
local notation "Strip" => WhiteBigonNativeReplayRow G k × Option (OwnerCornerRoster Kind a w cols)
local notation "StripBits" => prodBitEncoding (whiteBigonNativeReplayRowBits G k) (optionBitEncoding Owner)


variable {Coordinate Entry : Type} (coordinateBits : BitEncoding Coordinate) (entryBits : BitEncoding Entry)

private abbrev Layouts := liveHostSlotDirectoryBits

local notation "Registered" => registeredWhiteBigonStripBits StripBits coordinateBits


attribute [local irreducible] whiteBigonCompactHostAtClockProgram whiteBigonBoundHostStateProgram
  whiteBigonAppendArchiveTapeProgram whiteBigonRegisteredReplayProgram

end SymPlGH.Record
