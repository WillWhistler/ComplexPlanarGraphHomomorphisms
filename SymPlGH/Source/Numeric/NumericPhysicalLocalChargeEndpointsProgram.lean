module

public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeScopesProgram
public import SymPlGH.Source.Numeric.NumericFaceGaugeVariableIdsProgram
public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceIdentifierProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid local signed-charge endpoints

A positive local prefix starts at the face after its last front-row
dart and ends at that prefix site's base variable. The programs
compute both IDs from framed map and certificate tables. Invalid
indices use the standard total `getD 0` convention.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericPhysicalLocalChargeEndpointsProgram := natBitEncoding
abbrev NumericPhysicalLocalChargeEndpointsProgram.LN := listBitEncoding N_numericPhysicalLocalChargeEndpointsProgram
open NumericPhysicalLocalChargeEndpointsProgram
abbrev NumericPhysicalLocalChargeEndpointsProgram.NN := prodBitEncoding N_numericPhysicalLocalChargeEndpointsProgram N_numericPhysicalLocalChargeEndpointsProgram
abbrev NumericPhysicalLocalChargeEndpointsProgram.LNN := listBitEncoding NN
abbrev NumericPhysicalLocalChargeEndpointsProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) N_numericPhysicalLocalChargeEndpointsProgram
abbrev NumericPhysicalLocalChargeEndpointsProgram.SourceEncoding := prodBitEncoding HeaderEncoding LN
abbrev NumericPhysicalLocalChargeEndpointsProgram.InputEncoding := prodBitEncoding SourceEncoding NN
abbrev NumericPhysicalLocalChargeEndpointsProgram.Input :=
  ((((List ℕ × List ℕ) × ℕ) × List ℕ) × (ℕ × ℕ))

/-- Source-paid face-block ID of the face after the final dart of a
supplied positive local prefix. -/
noncomputable def numericPhysicalLocalChargeStartProgram :
    Program Input ℕ InputEncoding N_numericPhysicalLocalChargeEndpointsProgram := by
  let source : Program _ _ InputEncoding SourceEncoding :=
    projectFirst SourceEncoding NN
  let site : Program _ _ InputEncoding NN :=
    projectSecond SourceEncoding NN
  let header : Program _ _ InputEncoding HeaderEncoding :=
    (projectFirst HeaderEncoding LN).comp source
  let pairingsSelected : Program _ _ InputEncoding
      (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN) N_numericPhysicalLocalChargeEndpointsProgram).comp header
  let pairings : Program _ _ InputEncoding LN :=
    (projectFirst LN LN).comp pairingsSelected
  let rotation : Program _ _ InputEncoding LN :=
    (projectSecond HeaderEncoding LN).comp source
  let vertex : Program _ _ InputEncoding N_numericPhysicalLocalChargeEndpointsProgram :=
    (projectFirst N_numericPhysicalLocalChargeEndpointsProgram N_numericPhysicalLocalChargeEndpointsProgram).comp site
  let count : Program _ _ InputEncoding N_numericPhysicalLocalChargeEndpointsProgram :=
    (projectSecond N_numericPhysicalLocalChargeEndpointsProgram N_numericPhysicalLocalChargeEndpointsProgram).comp site
  let front : Program _ _ InputEncoding LN :=
    numericPhysicalFrontRowAtVertexProgram.comp
      (header.fanout (rotation.fanout vertex))
  let zero : Program _ _ InputEncoding N_numericPhysicalLocalChargeEndpointsProgram :=
    constant InputEncoding N_numericPhysicalLocalChargeEndpointsProgram 0
  let slot : Program _ _ InputEncoding N_numericPhysicalLocalChargeEndpointsProgram :=
    subtractSucc.comp (count.fanout zero)
  let dart : Program _ _ InputEncoding N_numericPhysicalLocalChargeEndpointsProgram :=
    (selectFramedListGetD N_numericPhysicalLocalChargeEndpointsProgram 0).comp
      (slot.fanout front)
  let pairedDart : Program _ _ InputEncoding N_numericPhysicalLocalChargeEndpointsProgram :=
    (selectFramedListGetD N_numericPhysicalLocalChargeEndpointsProgram 0).comp
      (dart.fanout pairings)
  let tables : Program _ _ InputEncoding
      (prodBitEncoding LN LN) :=
    rotation.fanout pairings
  let afterFace : Program _ _ InputEncoding N_numericPhysicalLocalChargeEndpointsProgram :=
    numericMapFaceIdentifierProgram.comp
      (tables.fanout pairedDart)
  let faceTable : Program _ _ InputEncoding LN :=
    numericMapFaceTableProgram.comp tables
  let faces : Program _ _ InputEncoding LN :=
    numericVertexRepresentatives.comp faceTable
  exact numericFaceGaugeFaceIdProgram.comp
    (afterFace.fanout faces)

/-- The local charge start is the face variable of the mate of the last front dart before the
    count. -/
@[simp] theorem numericPhysicalLocalChargeStartProgram_run
    (pairings selected : List ℕ) (primalRoot : ℕ)
    (rotation : List ℕ) (vertex count : ℕ) :
    numericPhysicalLocalChargeStartProgram.run
      ((((pairings, selected), primalRoot), rotation),
        (vertex, count)) =
      numericFaceGaugeFaceIdProgram.run
        (numericMapFaceIdentifierProgram.run
          ((rotation, pairings),
            pairings[(numericPhysicalFrontRowAtVertexProgram.run
              (((pairings, selected), primalRoot),
                (rotation, vertex)))[count - 1]?.getD 0]?.getD 0),
         numericVertexRepresentatives.run
           (numericMapFaceTable (rotation, pairings))) := by
  simp only [numericPhysicalLocalChargeStartProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    constant_run, subtractSucc_run,
    selectFramedListGetD_run,
    numericMapFaceTableProgram_run]

/-- Source-paid prefix-block ID of a supplied physical local site. -/
noncomputable def numericPhysicalLocalChargeTargetProgram :
    Program Input ℕ InputEncoding N_numericPhysicalLocalChargeEndpointsProgram := by
  let source : Program _ _ InputEncoding SourceEncoding :=
    projectFirst SourceEncoding NN
  let site : Program _ _ InputEncoding NN :=
    projectSecond SourceEncoding NN
  let header : Program _ _ InputEncoding HeaderEncoding :=
    (projectFirst HeaderEncoding LN).comp source
  let pairingsSelected : Program _ _ InputEncoding
      (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN) N_numericPhysicalLocalChargeEndpointsProgram).comp header
  let pairings : Program _ _ InputEncoding LN :=
    (projectFirst LN LN).comp pairingsSelected
  let rotation : Program _ _ InputEncoding LN :=
    (projectSecond HeaderEncoding LN).comp source
  let faceTable : Program _ _ InputEncoding LN :=
    numericMapFaceTableProgram.comp
      (rotation.fanout pairings)
  let faces : Program _ _ InputEncoding LN :=
    numericVertexRepresentatives.comp faceTable
  let vertices : Program _ _ InputEncoding LN :=
    numericVertexRepresentatives.comp rotation
  let sites : Program _ _ InputEncoding LNN :=
    numericPhysicalPrefixSitesProgram.comp source
  exact numericFaceGaugePrefixIdProgram.comp
    (faces.fanout (vertices.fanout (site.fanout sites)))

/-- The local charge target is the prefix variable of the vertex and count. -/
@[simp] theorem numericPhysicalLocalChargeTargetProgram_run
    (pairings selected : List ℕ) (primalRoot : ℕ)
    (rotation : List ℕ) (vertex count : ℕ) :
    numericPhysicalLocalChargeTargetProgram.run
      ((((pairings, selected), primalRoot), rotation),
        (vertex, count)) =
      numericFaceGaugePrefixIdProgram.run
        (numericVertexRepresentatives.run
          (numericMapFaceTable (rotation, pairings)),
         (numericVertexRepresentatives.run rotation,
          ((vertex, count),
            numericPhysicalPrefixSitesProgram.run
              (((pairings, selected), primalRoot),
                rotation)))) := by
  simp only [numericPhysicalLocalChargeTargetProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    numericMapFaceTableProgram_run]

/-- Pair the physical start-face and target-prefix variable IDs. -/
noncomputable def numericPhysicalLocalChargeEndpointsProgram :
    Program Input (ℕ × ℕ) InputEncoding
      (prodBitEncoding N_numericPhysicalLocalChargeEndpointsProgram N_numericPhysicalLocalChargeEndpointsProgram) :=
  numericPhysicalLocalChargeStartProgram.fanout
    numericPhysicalLocalChargeTargetProgram

/-- The endpoints program pairs the local charge start and target. -/
@[simp] theorem numericPhysicalLocalChargeEndpointsProgram_run
    (input : Input) :
    numericPhysicalLocalChargeEndpointsProgram.run input =
      (numericPhysicalLocalChargeStartProgram.run input,
        numericPhysicalLocalChargeTargetProgram.run input) :=
  rfl

end SymPlGH.Source
