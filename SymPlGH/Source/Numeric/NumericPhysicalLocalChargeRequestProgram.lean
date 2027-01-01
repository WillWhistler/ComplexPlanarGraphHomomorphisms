module

public import SymPlGH.Source.Numeric.NumericPhysicalLocalChargeEndpointsProgram
public import SymPlGH.Source.Numeric.NumericPhysicalTemplateChargeWordProgram
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid local signed-charge request

One physical local site supplies two base-variable endpoints and a
template-indexed signed word. This program joins their independently
costed printers under the site input encoding.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPhysicalLocalChargeRequestProgram := natBitEncoding
abbrev LN_numericPhysicalLocalChargeRequestProgram := listBitEncoding N_numericPhysicalLocalChargeRequestProgram
abbrev NumericPhysicalLocalChargeRequestProgram.NN := prodBitEncoding N_numericPhysicalLocalChargeRequestProgram N_numericPhysicalLocalChargeRequestProgram
open NumericPhysicalLocalChargeRequestProgram
abbrev NumericPhysicalLocalChargeRequestProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalLocalChargeRequestProgram LN_numericPhysicalLocalChargeRequestProgram) N_numericPhysicalLocalChargeRequestProgram
abbrev NumericPhysicalLocalChargeRequestProgram.SourceEncoding := prodBitEncoding HeaderEncoding LN_numericPhysicalLocalChargeRequestProgram
abbrev InputEncoding_numericPhysicalLocalChargeRequestProgram := prodBitEncoding SourceEncoding NN
abbrev NumericPhysicalLocalChargeRequestProgram.Letter := prodBitEncoding N_numericPhysicalLocalChargeRequestProgram boolBitEncoding
abbrev NumericPhysicalLocalChargeRequestProgram.Word := listBitEncoding Letter
abbrev NumericPhysicalLocalChargeRequestProgram.RequestEncoding :=
  prodBitEncoding NN Word

/-- Print one complete physical local-prefix charge request. -/
noncomputable def numericPhysicalLocalChargeRequestProgram :
    Program ((((List ℕ × List ℕ) × ℕ) × List ℕ) ×
      (ℕ × ℕ)) ((ℕ × ℕ) × List (ℕ × Bool))
      InputEncoding_numericPhysicalLocalChargeRequestProgram RequestEncoding := by
  let wordInput : Program _ _ InputEncoding_numericPhysicalLocalChargeRequestProgram
      (prodBitEncoding HeaderEncoding (prodBitEncoding LN_numericPhysicalLocalChargeRequestProgram NN)) :=
    associateRightProduct HeaderEncoding LN_numericPhysicalLocalChargeRequestProgram NN
  let word : Program _ _ InputEncoding_numericPhysicalLocalChargeRequestProgram Word :=
    numericPhysicalTemplatePrefixChargeWordProgram.comp
      wordInput
  exact numericPhysicalLocalChargeEndpointsProgram.fanout word

/-- A local charge request is its endpoints with the template prefix charge word. -/
@[simp] theorem numericPhysicalLocalChargeRequestProgram_run
    (header : (List ℕ × List ℕ) × ℕ)
    (rotation : List ℕ) (vertex count : ℕ) :
    numericPhysicalLocalChargeRequestProgram.run
      ((header, rotation), (vertex, count)) =
      (numericPhysicalLocalChargeEndpointsProgram.run
        ((header, rotation), (vertex, count)),
       numericPhysicalTemplatePrefixChargeWordProgram.run
        (header, (rotation, (vertex, count)))) :=
  rfl

end SymPlGH.Source
