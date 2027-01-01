module

public import SymPlGH.Source.Numeric.NumericPhysicalSignedWordReindexProgram
public import SymPlGH.Source.Numeric.NumericPhysicalPrefixChargeWordProgram
public import SymPlGH.Source.Numeric.NumericPhysicalRootChargeWordProgram
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram

/-!
# Source-paid charge words in template-list coordinates

The physical word printers name letters by vertex representative
dart IDs. The fixed-language packet compiler expects positions in the
vertex template list. These programs compose the word printers with
the checked reindexer, using the same public rotation table.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPhysicalTemplateChargeWordProgram := natBitEncoding
abbrev LN_numericPhysicalTemplateChargeWordProgram := listBitEncoding N_numericPhysicalTemplateChargeWordProgram
abbrev NumericPhysicalTemplateChargeWordProgram.NN := prodBitEncoding N_numericPhysicalTemplateChargeWordProgram N_numericPhysicalTemplateChargeWordProgram
open NumericPhysicalTemplateChargeWordProgram
abbrev NumericPhysicalTemplateChargeWordProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalTemplateChargeWordProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalTemplateChargeWordProgram LN_numericPhysicalTemplateChargeWordProgram) N_numericPhysicalTemplateChargeWordProgram
abbrev WordEncoding :=
  listBitEncoding (prodBitEncoding N_numericPhysicalTemplateChargeWordProgram boolBitEncoding)
abbrev NumericPhysicalTemplateChargeWordProgram.LocalInput := Header × (List ℕ × (ℕ × ℕ))
abbrev LocalEncoding :=
  prodBitEncoding HeaderEncoding (prodBitEncoding LN_numericPhysicalTemplateChargeWordProgram NN)
abbrev NumericPhysicalTemplateChargeWordProgram.RootInput := Header × List ℕ
abbrev RootEncoding := prodBitEncoding HeaderEncoding LN_numericPhysicalTemplateChargeWordProgram

/-- Print one residual local-prefix word with canonical template
indices in place of representative dart IDs. -/
noncomputable def numericPhysicalTemplatePrefixChargeWordProgram :
    Program LocalInput (List (ℕ × Bool))
      LocalEncoding WordEncoding := by
  let tail : Program _ _ LocalEncoding (prodBitEncoding LN_numericPhysicalTemplateChargeWordProgram NN) :=
    projectSecond HeaderEncoding (prodBitEncoding LN_numericPhysicalTemplateChargeWordProgram NN)
  let rotation : Program _ _ LocalEncoding LN_numericPhysicalTemplateChargeWordProgram :=
    (projectFirst LN_numericPhysicalTemplateChargeWordProgram NN).comp tail
  let vertices : Program _ _ LocalEncoding LN_numericPhysicalTemplateChargeWordProgram :=
    numericVertexRepresentatives.comp rotation
  let word : Program _ _ LocalEncoding WordEncoding :=
    numericPhysicalPrefixChargeWordAtVertexProgram
  exact numericPhysicalSignedWordReindexProgram.comp
    (vertices.fanout word)

/-- The template prefix charge word is the prefix charge word reindexed by vertex representatives. -/
@[simp] theorem numericPhysicalTemplatePrefixChargeWordProgram_run
    (header : Header) (rotation : List ℕ)
    (vertex count : ℕ) :
    numericPhysicalTemplatePrefixChargeWordProgram.run
      (header, (rotation, (vertex, count))) =
    numericPhysicalSignedWordReindexProgram.run
      (numericVertexRepresentatives.run rotation,
        numericPhysicalPrefixChargeWordAtVertexProgram.run
          (header, (rotation, (vertex, count)))) :=
  rfl

/-- Print the root charge word with canonical template indices. -/
noncomputable def numericPhysicalTemplateRootChargeWordProgram :
    Program RootInput (List (ℕ × Bool))
      RootEncoding WordEncoding := by
  let rotation : Program _ _ RootEncoding LN_numericPhysicalTemplateChargeWordProgram :=
    projectSecond HeaderEncoding LN_numericPhysicalTemplateChargeWordProgram
  let vertices : Program _ _ RootEncoding LN_numericPhysicalTemplateChargeWordProgram :=
    numericVertexRepresentatives.comp rotation
  let word : Program _ _ RootEncoding WordEncoding :=
    numericPhysicalRootChargeWordProgram
  exact numericPhysicalSignedWordReindexProgram.comp
    (vertices.fanout word)

/-- The template root charge word is the root charge word reindexed by vertex representatives. -/
@[simp] theorem numericPhysicalTemplateRootChargeWordProgram_run
    (header : Header) (rotation : List ℕ) :
    numericPhysicalTemplateRootChargeWordProgram.run
      (header, rotation) =
    numericPhysicalSignedWordReindexProgram.run
      (numericVertexRepresentatives.run rotation,
        numericPhysicalRootChargeWordProgram.run
          (header, rotation)) :=
  rfl

end SymPlGH.Source
