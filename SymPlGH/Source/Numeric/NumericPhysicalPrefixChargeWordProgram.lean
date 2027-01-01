module

public import SymPlGH.Source.Numeric.NumericPrefixChargeWordProgram
public import SymPlGH.Source.Numeric.NumericChargeWordPhysicalCapProgram
public import SymPlGH.Source.Numeric.NumericPhysicalFrontRowProgram
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram

/-!
# Physical signed charge word at a numbered prefix site

The standard-TM2 client constructs the whole symbolic word table,
the canonical vertex-ID table, and the chosen vertex's physical front
row from the public numeric pairing, selected-parent-dart, root and
rotation tables. A supplied vertex ID and prefix count select one
signed charge word.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPhysicalPrefixChargeWordProgram := natBitEncoding
abbrev NumericPhysicalPrefixChargeWordProgram.B := boolBitEncoding
open NumericPhysicalPrefixChargeWordProgram
abbrev LN_numericPhysicalPrefixChargeWordProgram := listBitEncoding N_numericPhysicalPrefixChargeWordProgram
abbrev NumericPhysicalPrefixChargeWordProgram.LLN := listBitEncoding LN_numericPhysicalPrefixChargeWordProgram
abbrev NumericPhysicalPrefixChargeWordProgram.NN := prodBitEncoding N_numericPhysicalPrefixChargeWordProgram N_numericPhysicalPrefixChargeWordProgram
abbrev NumericPhysicalPrefixChargeWordProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram) N_numericPhysicalPrefixChargeWordProgram
abbrev InputEncoding_numericPhysicalPrefixChargeWordProgram :=
  prodBitEncoding HeaderEncoding
    (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram NN)
abbrev NumericPhysicalPrefixChargeWordProgram.ContextEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram)
    (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram N_numericPhysicalPrefixChargeWordProgram)
abbrev NumericPhysicalPrefixChargeWordProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalPrefixChargeWordProgram.Input := Header × (List ℕ × (ℕ × ℕ))

/-- Compute one signed charge word from public physical tables and a
numeric vertex/prefix site. -/
noncomputable def numericPhysicalPrefixChargeWordAtVertexProgram :
    Program Input (List (ℕ × Bool)) InputEncoding_numericPhysicalPrefixChargeWordProgram
      (listBitEncoding (prodBitEncoding N_numericPhysicalPrefixChargeWordProgram B)) := by
  let header : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram HeaderEncoding :=
    projectFirst HeaderEncoding (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram NN)
  let tail : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram NN) :=
    projectSecond HeaderEncoding (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram NN)
  let rotation : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram :=
    (projectFirst LN_numericPhysicalPrefixChargeWordProgram NN).comp tail
  let site : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram NN :=
    (projectSecond LN_numericPhysicalPrefixChargeWordProgram NN).comp tail
  let vertex : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram N_numericPhysicalPrefixChargeWordProgram :=
    (projectFirst N_numericPhysicalPrefixChargeWordProgram N_numericPhysicalPrefixChargeWordProgram).comp site
  let count : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram N_numericPhysicalPrefixChargeWordProgram :=
    (projectSecond N_numericPhysicalPrefixChargeWordProgram N_numericPhysicalPrefixChargeWordProgram).comp site
  let pair_rows : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram
      (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram) :=
    (projectFirst (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram) N_numericPhysicalPrefixChargeWordProgram).comp header
  let pairings : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram :=
    (projectFirst LN_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram).comp pair_rows
  let selected : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram :=
    (projectSecond LN_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram).comp pair_rows
  let root : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram N_numericPhysicalPrefixChargeWordProgram :=
    (projectSecond (prodBitEncoding LN_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram) N_numericPhysicalPrefixChargeWordProgram).comp header
  let vertexIds : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram :=
    numericVertexAllIdentifiers.comp rotation
  let context : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram ContextEncoding :=
    (pairings.fanout vertexIds).fanout
      (selected.fanout root)
  let wordTable : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram LLN :=
    numericPhysicalChargeWordSweepProgram.comp
      (header.fanout rotation)
  let frontRow : Program _ _ InputEncoding_numericPhysicalPrefixChargeWordProgram LN_numericPhysicalPrefixChargeWordProgram :=
    numericPhysicalFrontRowAtVertexProgram.comp
      (header.fanout (rotation.fanout vertex))
  exact numericPrefixChargeWordProgram.comp
    ((wordTable.fanout context).fanout
      (count.fanout frontRow))

/-- The prefix charge word at a vertex is the prefix charge word of the swept charge words over the
    front row. -/
@[simp] theorem numericPhysicalPrefixChargeWordAtVertexProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) (vertex count : ℕ) :
    numericPhysicalPrefixChargeWordAtVertexProgram.run
      (((pairings, selected), root),
        (rotation, (vertex, count))) =
      numericPrefixChargeWordProgram.run
        ((numericPhysicalChargeWordSweepProgram.run
            (((pairings, selected), root), rotation),
          ((pairings, numericVertexAllIdentifiers.run rotation),
            (selected, root))),
          (count,
            numericPhysicalFrontRowAtVertexProgram.run
              (((pairings, selected), root),
                (rotation, vertex)))) := by
  rfl

end SymPlGH.Source
