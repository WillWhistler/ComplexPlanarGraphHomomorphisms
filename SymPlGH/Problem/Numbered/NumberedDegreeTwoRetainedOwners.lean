module

public import SymPlGH.Problem.Checkerboard.CheckerboardNumberedOwnerBranch

/-!
# Keep old coefficient addresses through a degree-two cut
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.UnitEquation SymPlGH.NativeOwner
open SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} {Owners : Type}
  (ownerBits : BitEncoding Owners)

private abbrev Core := CheckerboardReplayState G k
private abbrev CoreBits := checkerboardReplayStateBits G k
private abbrev PairBits := prodBitEncoding (CoreBits (G := G) (k := k)) ownerBits
private abbrev CutBits := prodBitEncoding (PairBits (G := G) (k := k) ownerBits) fieldedCheckerboardStepBits
private abbrev WriteBits := prodBitEncoding (CoreBits (G := G) (k := k)) (CutBits (G := G) (k := k) ownerBits)

local notation "Cut" => ((CheckerboardReplayState G k × Owners) × FieldedCheckerboardStep)
local notation "Writer" => Program (CheckerboardReplayState G k × Cut) (Option Owners)
  (WriteBits (G := G) (k := k) ownerBits) (optionBitEncoding ownerBits)

variable (left right : ScalarLedger G k) (menu : List (NativePassageFactors (ScalarLedger G k)))
  (turn : ScalarLedger G k →* ScalarLedger G k)
  (whiteBigon openFold : Program ((CheckerboardReplayState G k × Owners) × FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k))
    (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) ownerBits) fieldedCheckerboardStepBits)
    (optionBitEncoding (checkerboardReplayStateBits G k)))

end SymPlGH.Record
