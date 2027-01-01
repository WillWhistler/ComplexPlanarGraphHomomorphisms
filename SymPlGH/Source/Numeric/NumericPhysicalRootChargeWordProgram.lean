module

public import SymPlGH.Source.Numeric.NumericPhysicalPrefixChargePacketProgram
public import SymPlGH.Source.Numeric.NumericSelectedChildTourProgram

/-!
# Source-paid signed root charge word

The root's complete physical rotation row supplies its selected
children in cyclic order. Their positive symbolic words are read
from the source-computed word table, reversed, marked inverse and
concatenated. This yields the signed root charge chain.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPhysicalRootChargeWordProgram := natBitEncoding
abbrev NumericPhysicalRootChargeWordProgram.B := boolBitEncoding
open NumericPhysicalRootChargeWordProgram
abbrev LN_numericPhysicalRootChargeWordProgram := listBitEncoding N_numericPhysicalRootChargeWordProgram
abbrev NumericPhysicalRootChargeWordProgram.LLN := listBitEncoding LN_numericPhysicalRootChargeWordProgram
abbrev NumericPhysicalRootChargeWordProgram.LP := listBitEncoding (prodBitEncoding N_numericPhysicalRootChargeWordProgram B)
abbrev NumericPhysicalRootChargeWordProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram) N_numericPhysicalRootChargeWordProgram
abbrev InputEncoding_numericPhysicalRootChargeWordProgram :=
  prodBitEncoding HeaderEncoding LN_numericPhysicalRootChargeWordProgram
abbrev NumericPhysicalRootChargeWordProgram.ContextEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram)
    (prodBitEncoding LN_numericPhysicalRootChargeWordProgram N_numericPhysicalRootChargeWordProgram)
abbrev NumericPhysicalRootChargeWordProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalRootChargeWordProgram.Input := Header × List ℕ

/-- Compute the complete signed root charge word from the public
physical pairing, selected-dart, root and rotation tables. -/
noncomputable def numericPhysicalRootChargeWordProgram :
    Program Input (List (ℕ × Bool)) InputEncoding_numericPhysicalRootChargeWordProgram LP := by
  let header : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram HeaderEncoding :=
    projectFirst HeaderEncoding LN_numericPhysicalRootChargeWordProgram
  let rotation : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram :=
    projectSecond HeaderEncoding LN_numericPhysicalRootChargeWordProgram
  let pair_rows : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram
      (prodBitEncoding LN_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram) :=
    (projectFirst (prodBitEncoding LN_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram) N_numericPhysicalRootChargeWordProgram).comp header
  let pairings : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram :=
    (projectFirst LN_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram).comp pair_rows
  let selected : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram :=
    (projectSecond LN_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram).comp pair_rows
  let root : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram N_numericPhysicalRootChargeWordProgram :=
    (projectSecond (prodBitEncoding LN_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram) N_numericPhysicalRootChargeWordProgram).comp header
  let vertexIds : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram :=
    numericVertexAllIdentifiers.comp rotation
  let context : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram ContextEncoding :=
    (pairings.fanout vertexIds).fanout
      (selected.fanout root)
  let children : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram LN_numericPhysicalRootChargeWordProgram :=
    numericRootSelectedChildrenTourProgram.comp
      (context.fanout (rotation.fanout root))
  let wordTable : Program _ _ InputEncoding_numericPhysicalRootChargeWordProgram LLN :=
    numericPhysicalChargeWordSweepProgram
  exact numericInverseChargeBlocksProgram.comp
    (wordTable.fanout children)

/-- The root charge word is the inverse charge blocks of the root's selected children. -/
@[simp] theorem numericPhysicalRootChargeWordProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) :
    numericPhysicalRootChargeWordProgram.run
      (((pairings, selected), root), rotation) =
      numericInverseChargeBlocksProgram.run
        (numericPhysicalChargeWordSweepProgram.run
          (((pairings, selected), root), rotation),
          numericRootSelectedChildrenTourProgram.run
            (((pairings,
                numericVertexAllIdentifiers.run rotation),
              (selected, root)),
              (rotation, root))) := by
  rfl

end SymPlGH.Source
