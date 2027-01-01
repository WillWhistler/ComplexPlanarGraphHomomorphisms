module

public import SymPlGH.Source.Numeric.NumericPhysicalTemplateChargeWordProgram
public import SymPlGH.Source.Numeric.NumericFaceGaugeVariableIdsProgram
public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceTableProgram

/-!
# Source-paid root signed-charge request

The root request starts at the dual-root face variable, ends at the
primal-root vertex charge variable, and carries the template-indexed
root charge word. Both endpoint IDs are looked up in the physically
printed face and vertex lists.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericPhysicalRootChargeRequestProgram := natBitEncoding
abbrev LN_numericPhysicalRootChargeRequestProgram := listBitEncoding N_numericPhysicalRootChargeRequestProgram
abbrev NumericPhysicalRootChargeRequestProgram.Letter := prodBitEncoding N_numericPhysicalRootChargeRequestProgram boolBitEncoding
open NumericPhysicalRootChargeRequestProgram
abbrev NumericPhysicalRootChargeRequestProgram.Word := listBitEncoding Letter
abbrev NumericPhysicalRootChargeRequestProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram) N_numericPhysicalRootChargeRequestProgram
abbrev NumericPhysicalRootChargeRequestProgram.SourceEncoding := prodBitEncoding HeaderEncoding LN_numericPhysicalRootChargeRequestProgram
abbrev InputEncoding_numericPhysicalRootChargeRequestProgram := prodBitEncoding SourceEncoding N_numericPhysicalRootChargeRequestProgram
abbrev NumericPhysicalRootChargeRequestProgram.RequestEncoding :=
  prodBitEncoding (prodBitEncoding N_numericPhysicalRootChargeRequestProgram N_numericPhysicalRootChargeRequestProgram) Word

/-- Print the root charge request from map tables and a supplied
dual-root face identifier. -/
noncomputable def numericPhysicalRootChargeRequestProgram :
    Program ((((List ℕ × List ℕ) × ℕ) × List ℕ) × ℕ)
      ((ℕ × ℕ) × List (ℕ × Bool))
      InputEncoding_numericPhysicalRootChargeRequestProgram RequestEncoding := by
  let source : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram SourceEncoding :=
    projectFirst SourceEncoding N_numericPhysicalRootChargeRequestProgram
  let dualRoot : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram N_numericPhysicalRootChargeRequestProgram :=
    projectSecond SourceEncoding N_numericPhysicalRootChargeRequestProgram
  let header : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram HeaderEncoding :=
    (projectFirst HeaderEncoding LN_numericPhysicalRootChargeRequestProgram).comp source
  let pairingsSelected : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram
      (prodBitEncoding LN_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram) :=
    (projectFirst (prodBitEncoding LN_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram) N_numericPhysicalRootChargeRequestProgram).comp header
  let pairings : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram :=
    (projectFirst LN_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram).comp pairingsSelected
  let primalRoot : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram N_numericPhysicalRootChargeRequestProgram :=
    (projectSecond (prodBitEncoding LN_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram) N_numericPhysicalRootChargeRequestProgram).comp header
  let rotation : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram :=
    (projectSecond HeaderEncoding LN_numericPhysicalRootChargeRequestProgram).comp source
  let faceTable : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram :=
    numericMapFaceTableProgram.comp
      (rotation.fanout pairings)
  let faces : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram :=
    numericVertexRepresentatives.comp faceTable
  let vertices : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram LN_numericPhysicalRootChargeRequestProgram :=
    numericVertexRepresentatives.comp rotation
  let start : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram N_numericPhysicalRootChargeRequestProgram :=
    numericFaceGaugeFaceIdProgram.comp
      (dualRoot.fanout faces)
  let target : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram N_numericPhysicalRootChargeRequestProgram :=
    numericFaceGaugeChargeIdProgram.comp
      (faces.fanout (primalRoot.fanout vertices))
  let word : Program _ _ InputEncoding_numericPhysicalRootChargeRequestProgram Word :=
    numericPhysicalTemplateRootChargeWordProgram.comp source
  exact (start.fanout target).fanout word

/-- The root charge request runs from the face variable of the dual root to the charge variable of
    the primal root with the template root charge word. -/
@[simp] theorem numericPhysicalRootChargeRequestProgram_run
    (pairings selected : List ℕ) (primalRoot : ℕ)
    (rotation : List ℕ) (dualRoot : ℕ) :
    numericPhysicalRootChargeRequestProgram.run
      ((((pairings, selected), primalRoot), rotation),
        dualRoot) =
      ((numericFaceGaugeFaceIdProgram.run
          (dualRoot,
            numericVertexRepresentatives.run
              (numericMapFaceTable (rotation, pairings))),
        numericFaceGaugeChargeIdProgram.run
          (numericVertexRepresentatives.run
            (numericMapFaceTable (rotation, pairings)),
           (primalRoot,
             numericVertexRepresentatives.run rotation))),
       numericPhysicalTemplateRootChargeWordProgram.run
        (((pairings, selected), primalRoot), rotation)) := by
  simp [numericPhysicalRootChargeRequestProgram,
    numericMapFaceTableProgram_run]

end SymPlGH.Source
