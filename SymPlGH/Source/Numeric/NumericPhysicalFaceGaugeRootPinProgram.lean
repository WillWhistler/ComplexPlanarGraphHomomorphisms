module

public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeBaseMarkersProgram
public import SymPlGH.Source.Numeric.NumericFaceGaugeVariableIdsProgram
public import SymPlGH.Source.Numeric.NumericFaceGaugePinRowProgram

/-!
# Source-paid root-face pin row

The supplied dual-root face identifier is looked up in the printed
face-representative list. The resulting physical variable ID is then
used as the singleton scope of the fixed-language identity pin.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.CSP

abbrev N_numericPhysicalFaceGaugeRootPinProgram := natBitEncoding
abbrev NumericPhysicalFaceGaugeRootPinProgram.LN := listBitEncoding N_numericPhysicalFaceGaugeRootPinProgram
open NumericPhysicalFaceGaugeRootPinProgram
abbrev NumericPhysicalFaceGaugeRootPinProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) N_numericPhysicalFaceGaugeRootPinProgram
abbrev NumericPhysicalFaceGaugeRootPinProgram.SourceEncoding := prodBitEncoding HeaderEncoding LN
abbrev NumericPhysicalFaceGaugeRootPinProgram.InputEncoding := prodBitEncoding SourceEncoding N_numericPhysicalFaceGaugeRootPinProgram

/-- Print the root pin after looking up the supplied dual-root ID in
the physical face block. -/
noncomputable def numericPhysicalFaceGaugeRootPinProgram
    (pinLabel : ℕ) :
    Program ((((List ℕ × List ℕ) × ℕ) × List ℕ) × ℕ)
      RawConstraint InputEncoding RawConstraint.bitEncoding := by
  let source : Program _ _ InputEncoding SourceEncoding :=
    projectFirst SourceEncoding N_numericPhysicalFaceGaugeRootPinProgram
  let root : Program _ _ InputEncoding N_numericPhysicalFaceGaugeRootPinProgram :=
    projectSecond SourceEncoding N_numericPhysicalFaceGaugeRootPinProgram
  let header : Program _ _ InputEncoding HeaderEncoding :=
    (projectFirst HeaderEncoding LN).comp source
  let pairingsSelected : Program _ _ InputEncoding
      (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN) N_numericPhysicalFaceGaugeRootPinProgram).comp header
  let pairings : Program _ _ InputEncoding LN :=
    (projectFirst LN LN).comp pairingsSelected
  let rotation : Program _ _ InputEncoding LN :=
    (projectSecond HeaderEncoding LN).comp source
  let faceTable : Program _ _ InputEncoding LN :=
    numericMapFaceTableProgram.comp (rotation.fanout pairings)
  let faces : Program _ _ InputEncoding LN :=
    numericVertexRepresentatives.comp faceTable
  let faceId : Program _ _ InputEncoding N_numericPhysicalFaceGaugeRootPinProgram :=
    numericFaceGaugeFaceIdProgram.comp (root.fanout faces)
  exact (numericFaceGaugePinRowProgram pinLabel).comp faceId

/-- The root pin constraint has the pin label and the face variable of the dual root. -/
@[simp] theorem numericPhysicalFaceGaugeRootPinProgram_run
    (pinLabel : ℕ) (pairings selected : List ℕ)
    (primalRoot : ℕ) (rotation : List ℕ)
    (dualRoot : ℕ) :
    (numericPhysicalFaceGaugeRootPinProgram pinLabel).run
      ((((pairings, selected), primalRoot), rotation),
        dualRoot) =
      ⟨pinLabel,
        [numericFaceGaugeFaceIdProgram.run
          (dualRoot,
            numericVertexRepresentatives.run
              (numericMapFaceTable (rotation, pairings)))]⟩ := by
  simp [numericPhysicalFaceGaugeRootPinProgram,
    numericMapFaceTableProgram_run]

end SymPlGH.Source
