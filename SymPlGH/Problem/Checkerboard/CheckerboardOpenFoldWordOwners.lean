module

public import SymPlGH.Problem.Folded.FoldedDecoderWordOwners
public import SymPlGH.Problem.Checkerboard.CheckerboardOpenFoldRegionCut
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoWordOwner

/-!
# Join the measured folded region and its new decoder rows
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2850

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Kind : Type} {a w cols count l r : ℕ} {P : Presentation l r}
  (kindBits : BitEncoding Kind) (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols)

private abbrev B := originalDecoderOccurrencesBits
private abbrev W := addressedWordBits
private abbrev R := checkerboardReplayOpenFoldReceiptBits
private abbrev L := listBitEncoding natBitEncoding
private abbrev Step := fieldedCheckerboardStepBits
private abbrev State := checkerboardReplayStateBits G k
private abbrev Numbered := numberedFoldedReplayOwnersBits
local notation "Core" => CheckerboardReplayState G k
local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "Registry" => wordOwnerRegistryBits (a := a) (w := w) (cols := cols) kindBits
local notation "OwnerBits" => numberedWordReplayOwnersBits (a := a) (w := w) (cols := cols) B kindBits
local notation "Pair" => prodBitEncoding (State (G := G) (k := k)) OwnerBits
local notation "Measured" => (Core × NumberedFoldedReplayOwners)
local notation "MeasuredBits" => prodBitEncoding (State (G := G) (k := k)) Numbered
local notation "Move" => ((Core × Owners) × FieldedCheckerboardStep)
local notation "MoveBits" => prodBitEncoding Pair Step
local notation "After" => Measured × Move
local notation "AfterBits" => prodBitEncoding MeasuredBits MoveBits
local notation "Reply" => optionBitEncoding Pair

variable (menu : Program CheckerboardReplayOpenFoldReceipt (Option (NativeFoldedDecoder.Receipt P))
    checkerboardReplayOpenFoldReceiptBits (optionBitEncoding (NativeFoldedDecoder.receiptBits P)))
  (fallback : NativeFoldedDecoder.Receipt P)
  (portLabels : Program ((CheckerboardReplayState G k × NumberedFoldedReplayOwners) ×
    (((CheckerboardReplayState G k × NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols) ×
      FieldedCheckerboardStep) × CheckerboardReplayOpenFoldReceipt))
    (List ℕ) (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) numberedFoldedReplayOwnersBits)
      (prodBitEncoding (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k)
        (numberedWordReplayOwnersBits originalDecoderOccurrencesBits kindBits)) fieldedCheckerboardStepBits)
        checkerboardReplayOpenFoldReceiptBits)) (listBitEncoding natBitEncoding))

variable (paid : Program ((CheckerboardReplayState G k × NumberedFoldedReplayOwners) × FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k × NumberedFoldedReplayOwners))
    (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) numberedFoldedReplayOwnersBits)
      fieldedCheckerboardStepBits)
    (optionBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) numberedFoldedReplayOwnersBits)))

attribute [local irreducible] foldedDecoderWordOwnersProgram lastFoldedRecipeReceiptProgram

end SymPlGH.Record
