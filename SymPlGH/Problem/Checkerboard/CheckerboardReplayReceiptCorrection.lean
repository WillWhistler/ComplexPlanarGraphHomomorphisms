module

public import SymPlGH.Problem.Checkerboard.CheckerboardPaidWordReplay
public import SymPlGH.Problem.Checkerboard.CheckerboardFoldedOwnerRecipe
public import SymPlGH.Problem.Fielded.FieldedPaidReplayCorrection

/-!
# Read folded field factors from the actual replay receipts

The finite menu supplies one factor at a folded decoder key.
The fan ledgers remain within their original coefficient reads.
The inverse-order correction is read separately from the move trace.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2550

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

private abbrev Key := NativeFoldedDecoder.keyBits
private abbrev Fold := checkerboardReplayOpenFoldReceiptBits
private abbrev Payment := checkerboardReplayPaymentBits G k
private abbrev Keys (keys : List NativeFoldedDecoder.Key) := finBitEncoding (keys.length+1)
private abbrev Names (keys : List NativeFoldedDecoder.Key) := listBitEncoding (Keys keys)
local notation "E" => ScalarLedger G k

variable {Context Kind : Type} {a w cols : ℕ} {bits : BitEncoding Context} (kindBits : BitEncoding Kind)
  (replay : Program Context (Option (CheckerboardPaidWordState G k Kind a w cols)) bits
    (optionBitEncoding (checkerboardPaidWordStateBits G k a w cols kindBits)))

end SymPlGH.Record
