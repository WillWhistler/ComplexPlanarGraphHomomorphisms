module

public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeScopesProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid markers for physical face-gauge base variables

The base block has one variable for each printed face representative,
vertex representative and local prefix site. Each printed carrier is
mapped to one unit marker, then the three marker lists are appended.
The output length is thereby paid by physical source frames.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericPhysicalFaceGaugeBaseMarkersProgram := natBitEncoding
abbrev NumericPhysicalFaceGaugeBaseMarkersProgram.LN := listBitEncoding N_numericPhysicalFaceGaugeBaseMarkersProgram
open NumericPhysicalFaceGaugeBaseMarkersProgram
abbrev NumericPhysicalFaceGaugeBaseMarkersProgram.NN := prodBitEncoding N_numericPhysicalFaceGaugeBaseMarkersProgram N_numericPhysicalFaceGaugeBaseMarkersProgram
abbrev NumericPhysicalFaceGaugeBaseMarkersProgram.LNN := listBitEncoding NN
abbrev NumericPhysicalFaceGaugeBaseMarkersProgram.LU := listBitEncoding unitBitEncoding
abbrev NumericPhysicalFaceGaugeBaseMarkersProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) N_numericPhysicalFaceGaugeBaseMarkersProgram
abbrev NumericPhysicalFaceGaugeBaseMarkersProgram.InputEncoding :=
  prodBitEncoding HeaderEncoding LN

/-- Print one marker for each base face, charge and prefix variable
from the public pairing, rotation and selected-parent tables. -/
noncomputable def numericPhysicalFaceGaugeBaseMarkersProgram :
    Program (((List ℕ × List ℕ) × ℕ) × List ℕ)
      (List Unit) InputEncoding LU := by
  let header : Program _ _ InputEncoding HeaderEncoding :=
    projectFirst HeaderEncoding LN
  let pairingsSelected : Program _ _ InputEncoding
      (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN) N_numericPhysicalFaceGaugeBaseMarkersProgram).comp header
  let pairings : Program _ _ InputEncoding LN :=
    (projectFirst LN LN).comp pairingsSelected
  let rotation : Program _ _ InputEncoding LN :=
    projectSecond HeaderEncoding LN
  let faceTable : Program _ _ InputEncoding LN :=
    numericMapFaceTableProgram.comp (rotation.fanout pairings)
  let faces : Program _ _ InputEncoding LN :=
    numericVertexRepresentatives.comp faceTable
  let vertices : Program _ _ InputEncoding LN :=
    numericVertexRepresentatives.comp rotation
  let sites : Program _ _ InputEncoding LNN :=
    numericPhysicalPrefixSitesProgram
  let faceMarkers : Program _ _ InputEncoding LU :=
    (mapFramedList (constant N_numericPhysicalFaceGaugeBaseMarkersProgram unitBitEncoding ())).comp faces
  let vertexMarkers : Program _ _ InputEncoding LU :=
    (mapFramedList (constant N_numericPhysicalFaceGaugeBaseMarkersProgram unitBitEncoding ())).comp vertices
  let siteMarkers : Program _ _ InputEncoding LU :=
    (mapFramedList (constant NN unitBitEncoding ())).comp sites
  let firstTwo : Program _ _ InputEncoding LU :=
    (appendFramedList unitBitEncoding).comp
      (faceMarkers.fanout vertexMarkers)
  exact (appendFramedList unitBitEncoding).comp
    (firstTwo.fanout siteMarkers)

/-- The base markers have one entry per face, per vertex and per prefix site. -/
@[simp] theorem numericPhysicalFaceGaugeBaseMarkersProgram_run
    (pairings selected : List ℕ) (root : ℕ)
    (rotation : List ℕ) :
    numericPhysicalFaceGaugeBaseMarkersProgram.run
      (((pairings, selected), root), rotation) =
      (numericVertexRepresentatives.run
        (numericMapFaceTable (rotation, pairings))).map
          (fun _ => ()) ++
      (numericVertexRepresentatives.run rotation).map
          (fun _ => ()) ++
      (numericPhysicalPrefixSitesProgram.run
        (((pairings, selected), root), rotation)).map
          (fun _ => ()) := by
  simp only [numericPhysicalFaceGaugeBaseMarkersProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    mapFramedList_run, appendFramedList_run,
    numericMapFaceTableProgram_run]

end SymPlGH.Source
