module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayState
public import SymPlGH.Problem.Folded.FoldedOwnerRecipeSources
public import SymPlGH.Problem.Folded.FoldedRationalBodyInput
public import SymPlGH.Problem.Folded.FoldedRegionRecipeData
public import SymPlGH.Problem.BlackLeaf.BlackLeafDetachedRecordData
public import SymPlGH.Complexity.Structured.SumTwoWay

/-!
# The coefficient and source archive alongside physical replay

An original coefficient keeps its entrance atlas index. Each new
coefficient records its fold, ordered body instructions and inputs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The selected fold receipt, measured body/cap operations, prior
coefficient handles, retained slot, ordered source references, and
the whole transported roster used by the paid bank expansion. -/
abbrev FoldedOwnerRecipeRow := CheckerboardReplayOpenFoldReceipt ×
  ((RationalBodyGraftInput × List BodyEdit) × (List ℕ ×
    (FoldedOwnerVacuumRow × (List FoldedVacuumSource × List FoldedVacuumSource))))

/-- The shared body and its ordered source rosters. An open petal
stores its paid attachment receipt. A fused sweep region keeps
both gathered shores and has no petal attachment. -/
abbrev FoldedRegionOwnerRecipeRow := Option CheckerboardReplayOpenFoldReceipt ×
  (FoldedRegionRecipeBody × (FoldedOwnerVacuumRow × (List FoldedVacuumSource × List FoldedVacuumSource)))

/-- The normalized closed root reads its original host and bound
record columns. Its live row records the newly named source. -/
abbrev DetachedOwnerRecipeRow := BlackLeafDetachedRecordRoot × FoldedOwnerVacuumRow

/-- A body entry of the recipe archive. -/
abbrev FoldedOwnerRecipeBodyEntry := FoldedOwnerRecipeRow ⊕ (FoldedRegionOwnerRecipeRow ⊕ DetachedOwnerRecipeRow)
/-- An entry of the recipe archive: a count or a body entry. -/
abbrev FoldedOwnerRecipeEntry := ℕ ⊕ FoldedOwnerRecipeBodyEntry

/-- A folded recipe entry. -/
abbrev FoldedOwnerRecipeEntry.folded (row : FoldedOwnerRecipeRow) : FoldedOwnerRecipeEntry :=
  .inr (.inl row)

/-- A region recipe entry. -/
abbrev FoldedOwnerRecipeEntry.region (row : FoldedRegionOwnerRecipeRow) : FoldedOwnerRecipeEntry :=
  .inr (.inr (.inl row))

/-- A detached recipe entry. -/
abbrev FoldedOwnerRecipeEntry.detached (row : DetachedOwnerRecipeRow) : FoldedOwnerRecipeEntry :=
  .inr (.inr (.inr row))

/-- The live row of a coefficient written by a paid owner move. -/
def FoldedOwnerRecipeEntry.vacuum : FoldedOwnerRecipeEntry → Option FoldedOwnerVacuumRow
  | .inl _ => none
  | .inr (.inl row) => some row.2.2.2.1
  | .inr (.inr (.inl row)) => some row.2.2.1
  | .inr (.inr (.inr row)) => some row.2

/-- Atlas leaves, cups and compound coefficients share one immutable
indexed archive. The second archive holds source references. -/
abbrev FoldedOwnerRecipeStore := List FoldedOwnerRecipeEntry × FoldedOwnerSourceArchive

/-- The measured body and caps, existing site-to-coefficient index,
and the same source roster before and after current transport. -/
abbrev FoldedOwnerRecipeInput := (RationalBodyGraftInput × List BodyEdit) ×
  (List (Option ℕ) × (List FoldedVacuumSource × List FoldedVacuumSource))

abbrev N_foldedOwnerRecipeArchive := natBitEncoding
abbrev NL_foldedOwnerRecipeArchive := listBitEncoding N_foldedOwnerRecipeArchive
abbrev FoldedOwnerRecipeArchive.Edits := listBitEncoding (prodBitEncoding N_foldedOwnerRecipeArchive (prodBitEncoding N_foldedOwnerRecipeArchive NL_foldedOwnerRecipeArchive))
open FoldedOwnerRecipeArchive
abbrev FoldedOwnerRecipeArchive.SS := listBitEncoding foldedVacuumSourceBits

/-- The bit encoding of `RationalBodyGraftInput × List BodyEdit`, as pairs of
    `rationalBodyGraftInputEncoding` and `Edits`. -/
abbrev foldedOwnerRecipeBodyBits : BitEncoding (RationalBodyGraftInput × List BodyEdit) :=
  prodBitEncoding rationalBodyGraftInputEncoding Edits

/-- The bit encoding of `FoldedOwnerRecipeRow`. -/
abbrev foldedOwnerRecipeRowBits : BitEncoding FoldedOwnerRecipeRow :=
  prodBitEncoding checkerboardReplayOpenFoldReceiptBits (prodBitEncoding foldedOwnerRecipeBodyBits
    (prodBitEncoding NL_foldedOwnerRecipeArchive (prodBitEncoding foldedOwnerVacuumRowBits (prodBitEncoding SS SS))))

/-- The bit encoding of `FoldedRegionOwnerRecipeRow`. -/
abbrev foldedRegionOwnerRecipeRowBits : BitEncoding FoldedRegionOwnerRecipeRow :=
  prodBitEncoding (optionBitEncoding checkerboardReplayOpenFoldReceiptBits) (prodBitEncoding foldedRegionRecipeBodyBits
    (prodBitEncoding foldedOwnerVacuumRowBits (prodBitEncoding SS SS)))

/-- The bit encoding of `DetachedOwnerRecipeRow`, as pairs of `blackLeafDetachedRecordRootBits` and
    `foldedOwnerVacuumRowBits`. -/
abbrev detachedOwnerRecipeRowBits : BitEncoding DetachedOwnerRecipeRow :=
  prodBitEncoding blackLeafDetachedRecordRootBits foldedOwnerVacuumRowBits

/-- The bit encoding of `FoldedOwnerRecipeBodyEntry`. -/
abbrev foldedOwnerRecipeBodyEntryBits : BitEncoding FoldedOwnerRecipeBodyEntry :=
  sumBitEncoding foldedOwnerRecipeRowBits (sumBitEncoding foldedRegionOwnerRecipeRowBits detachedOwnerRecipeRowBits)

/-- The bit encoding of `FoldedOwnerRecipeEntry`, as the sum of `N` and
    `foldedOwnerRecipeBodyEntryBits`. -/
abbrev foldedOwnerRecipeEntryBits : BitEncoding FoldedOwnerRecipeEntry :=
  sumBitEncoding N_foldedOwnerRecipeArchive foldedOwnerRecipeBodyEntryBits

/-- The bit encoding of `List FoldedOwnerRecipeEntry`, as lists encoded by
    `foldedOwnerRecipeEntryBits`. -/
abbrev foldedOwnerRecipeArchiveBits : BitEncoding (List FoldedOwnerRecipeEntry) :=
  listBitEncoding foldedOwnerRecipeEntryBits

/-- A folded recipe entry has the encoded size of its row plus `2`. -/
theorem foldedOwnerRecipeEntryBits_size_folded (row : FoldedOwnerRecipeRow) :
    foldedOwnerRecipeEntryBits.size (.folded row) = foldedOwnerRecipeRowBits.size row + 2 := by
  change (sumBitEncoding N_foldedOwnerRecipeArchive foldedOwnerRecipeBodyEntryBits).size (.inr (.inl row)) = _
  rw [sumBitEncoding_size_inr, sumBitEncoding_size_inl]

/-- The bit encoding of `FoldedOwnerRecipeStore`, as pairs of `foldedOwnerRecipeArchiveBits` and
    `foldedOwnerSourceArchiveBits`. -/
abbrev foldedOwnerRecipeStoreBits : BitEncoding FoldedOwnerRecipeStore :=
  prodBitEncoding foldedOwnerRecipeArchiveBits foldedOwnerSourceArchiveBits

/-- The bit encoding of `FoldedOwnerRecipeInput`. -/
abbrev foldedOwnerRecipeInputBits : BitEncoding FoldedOwnerRecipeInput :=
  prodBitEncoding foldedOwnerRecipeBodyBits
    (prodBitEncoding (listBitEncoding (optionBitEncoding N_foldedOwnerRecipeArchive)) (prodBitEncoding SS SS))

abbrev R_foldedOwnerRecipeArchive := checkerboardReplayOpenFoldReceiptBits
abbrev FoldedOwnerRecipeArchive.OR := optionBitEncoding R_foldedOwnerRecipeArchive

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

def foldedRecipeReceiptProgram : Program (CheckerboardReplayPayment G k) (Option CheckerboardReplayOpenFoldReceipt)
    (checkerboardReplayPaymentBits G k) OR :=
  twoWaySumProgram (constant (blackBigonStackFanLedgersBits G k) OR none)
    (twoWaySumProgram (constant (blackLeafReplayPaymentBits G k) OR none)
      (twoWaySumProgram (constant (blackBigonStackFanLedgersBits G k) OR none)
        (twoWaySumProgram (constant checkerboardReplayTerminalReceiptBits OR none)
          (twoWaySumProgram (constant (blackBigonStackFanLedgersBits G k) OR none) (optionSome R_foldedOwnerRecipeArchive)))))

abbrev FoldedOwnerRecipeArchive.Payment := checkerboardReplayPaymentBits G k
abbrev FoldedOwnerRecipeArchive.Payments := listBitEncoding (Payment (G := G) (k := k))

/-- Use the last payment of the actual replay result. -/
def lastFoldedRecipeReceiptProgram :
    Program (List (CheckerboardReplayPayment G k)) (Option CheckerboardReplayOpenFoldReceipt)
      Payments OR := by
  let payment := checkerboardReplayPaymentBits G k
  let payments := listBitEncoding payment
  let position := subtract.comp ((lengthFramedList payment).fanout (constant payments N_foldedOwnerRecipeArchive 1))
  let last := (selectOptionalFramedList payment).comp (position.fanout (Program.identity payments))
  let decoded := (mapOptionProgram (foldedRecipeReceiptProgram (G := G) (k := k))
    (CheckerboardReplayPayment.openFold ((0,0),false,none))).comp last
  exact (optionGetD OR none).comp decoded

end SymPlGH.Record
