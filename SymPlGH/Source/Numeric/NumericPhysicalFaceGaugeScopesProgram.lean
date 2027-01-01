module

public import SymPlGH.Source.Numeric.NumericFaceGaugeHostScopeProgram
public import SymPlGH.Source.Numeric.NumericPhysicalInitialFaceProgram
public import SymPlGH.Source.Numeric.NumericPhysicalFrontRowProgram
public import SymPlGH.Source.Numeric.NumericPhysicalPrefixSitesProgram
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceTableProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# All physical face-gauge host scopes

The input contains the public pairing and rotation tables and the
selected-parent and root rows. Source-paid machines print the face,
charge and prefix carrier lists. A retained row then emits the full
host scope at every canonical vertex representative.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericPhysicalFaceGaugeScopesProgram := natBitEncoding
abbrev NumericPhysicalFaceGaugeScopesProgram.LN := listBitEncoding N_numericPhysicalFaceGaugeScopesProgram
open NumericPhysicalFaceGaugeScopesProgram
abbrev NumericPhysicalFaceGaugeScopesProgram.NN := prodBitEncoding N_numericPhysicalFaceGaugeScopesProgram N_numericPhysicalFaceGaugeScopesProgram
abbrev NumericPhysicalFaceGaugeScopesProgram.LNN := listBitEncoding NN
abbrev NumericPhysicalFaceGaugeScopesProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalFaceGaugeScopesProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) N_numericPhysicalFaceGaugeScopesProgram
abbrev NumericPhysicalFaceGaugeScopesProgram.Input := Header × List ℕ
abbrev NumericPhysicalFaceGaugeScopesProgram.InputEncoding := prodBitEncoding HeaderEncoding LN
abbrev NumericPhysicalFaceGaugeScopesProgram.ClientEncoding := prodBitEncoding InputEncoding N_numericPhysicalFaceGaugeScopesProgram
abbrev NumericPhysicalFaceGaugeScopesProgram.CarriersEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) LNN

/-- One complete numeric host scope at a supplied canonical vertex
identifier. All carrier lists are recomputed from the retained input. -/
noncomputable def numericPhysicalFaceGaugeScopeAtVertexProgram :
    Program (Input × ℕ) (List ℕ)
      ClientEncoding LN := by
  let input : Program _ _ ClientEncoding InputEncoding :=
    projectFirst InputEncoding N_numericPhysicalFaceGaugeScopesProgram
  let vertex : Program _ _ ClientEncoding N_numericPhysicalFaceGaugeScopesProgram :=
    projectSecond InputEncoding N_numericPhysicalFaceGaugeScopesProgram
  let header : Program _ _ ClientEncoding HeaderEncoding :=
    (projectFirst HeaderEncoding LN).comp input
  let pairingsSelected : Program _ _ ClientEncoding
      (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN) N_numericPhysicalFaceGaugeScopesProgram).comp header
  let pairings : Program _ _ ClientEncoding LN :=
    (projectFirst LN LN).comp pairingsSelected
  let rotation : Program _ _ ClientEncoding LN :=
    (projectSecond HeaderEncoding LN).comp input
  let faceTable : Program _ _ ClientEncoding LN :=
    numericMapFaceTableProgram.comp
      (rotation.fanout pairings)
  let faces : Program _ _ ClientEncoding LN :=
    numericVertexRepresentatives.comp faceTable
  let vertices : Program _ _ ClientEncoding LN :=
    numericVertexRepresentatives.comp rotation
  let sites : Program _ _ ClientEncoding LNN :=
    numericPhysicalPrefixSitesProgram.comp input
  let physicalInput : Program _ _ ClientEncoding
      (prodBitEncoding HeaderEncoding (prodBitEncoding LN N_numericPhysicalFaceGaugeScopesProgram)) :=
    associateRightProduct HeaderEncoding LN N_numericPhysicalFaceGaugeScopesProgram
  let initialFace : Program _ _ ClientEncoding N_numericPhysicalFaceGaugeScopesProgram :=
    numericPhysicalInitialFaceProgram.comp physicalInput
  let front : Program _ _ ClientEncoding LN :=
    numericPhysicalFrontRowAtVertexProgram.comp physicalInput
  let carriers : Program _ _ ClientEncoding CarriersEncoding :=
    (faces.fanout vertices).fanout sites
  let scopeTail : Program _ _ ClientEncoding
      (prodBitEncoding NN LN) :=
    (initialFace.fanout vertex).fanout front
  exact numericFaceGaugeHostScopeProgram.comp
    (carriers.fanout scopeTail)

/-- The scope at a vertex is the host scope of its initial face, the vertex and its front row. -/
@[simp] theorem numericPhysicalFaceGaugeScopeAtVertexProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) (vertex : ℕ) :
    numericPhysicalFaceGaugeScopeAtVertexProgram.run
      (((((pairings, selected), root), rotation), vertex)) =
      numericFaceGaugeHostScopeProgram.run
        (((numericVertexRepresentatives.run
              (numericMapFaceTable
                (rotation, pairings)),
            numericVertexRepresentatives.run rotation),
          numericPhysicalPrefixSitesProgram.run
            (((pairings, selected), root), rotation)),
          ((numericPhysicalInitialFaceProgram.run
              (((pairings, selected), root),
                (rotation, vertex)), vertex),
            numericPhysicalFrontRowAtVertexProgram.run
              (((pairings, selected), root),
                (rotation, vertex)))) := by
  simp [numericPhysicalFaceGaugeScopeAtVertexProgram,
    numericMapFaceTableProgram_run]

/-- Print every physical host scope in canonical vertex order. -/
noncomputable def numericPhysicalFaceGaugeScopesProgram :
    Program Input (List (List ℕ)) InputEncoding
      (listBitEncoding LN) := by
  let rotation : Program _ _ InputEncoding LN :=
    projectSecond HeaderEncoding LN
  let vertices : Program _ _ InputEncoding LN :=
    numericVertexRepresentatives.comp rotation
  exact (retainedWordRow
    numericPhysicalFaceGaugeScopeAtVertexProgram).comp
      ((Program.identity InputEncoding).fanout vertices)

/-- The scopes program lists the scope at each vertex representative. -/
@[simp] theorem numericPhysicalFaceGaugeScopesProgram_run
    (header : Header) (rotation : List ℕ) :
    numericPhysicalFaceGaugeScopesProgram.run
      (header, rotation) =
      (numericVertexRepresentatives.run rotation).map
        (fun vertex =>
          numericPhysicalFaceGaugeScopeAtVertexProgram.run
            ((header, rotation), vertex)) := by
  simp [numericPhysicalFaceGaugeScopesProgram]

end SymPlGH.Source
