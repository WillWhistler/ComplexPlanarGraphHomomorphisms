module

public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid IDs for three face-gauge variable blocks

Given printed carrier lists, these programs compute the position of
a face, vertex, or prefix site in its block and add the lengths of
preceding blocks. A missing target receives the list-length fallback;
the physical bridge proves every valid target is present.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericFaceGaugeVariableIdsProgram.N := natBitEncoding
open NumericFaceGaugeVariableIdsProgram
abbrev NumericFaceGaugeVariableIdsProgram.LN := listBitEncoding N
abbrev NumericFaceGaugeVariableIdsProgram.NN := prodBitEncoding N N
abbrev NumericFaceGaugeVariableIdsProgram.LNN := listBitEncoding NN

/-- Face block ID from the printed face representatives. -/
noncomputable def numericFaceGaugeFaceIdProgram :
    Program (ℕ × List ℕ) ℕ
      (prodBitEncoding N LN) N :=
  firstIndexFramedList N

/-- A face variable is numbered by the face's position. -/
@[simp] theorem numericFaceGaugeFaceIdProgram_run
    (face : ℕ) (faces : List ℕ) :
    numericFaceGaugeFaceIdProgram.run (face, faces) =
      faces.idxOf face :=
  rfl

/-- Charge block ID, shifted past all face variables. -/
noncomputable def numericFaceGaugeChargeIdProgram :
    Program (List ℕ × (ℕ × List ℕ)) ℕ
      (prodBitEncoding LN (prodBitEncoding N LN)) N := by
  let inputEncoding := prodBitEncoding LN (prodBitEncoding N LN)
  let faceList : Program _ _ inputEncoding LN :=
    projectFirst LN (prodBitEncoding N LN)
  let vertexPair : Program _ _ inputEncoding (prodBitEncoding N LN) :=
    projectSecond LN (prodBitEncoding N LN)
  let faceCount : Program _ _ inputEncoding N :=
    (lengthFramedList N).comp faceList
  let vertexIndex : Program _ _ inputEncoding N :=
    (firstIndexFramedList N).comp vertexPair
  exact add.comp (faceCount.fanout vertexIndex)

/-- A charge variable is numbered after the faces by the vertex's position. -/
@[simp] theorem numericFaceGaugeChargeIdProgram_run
    (faces : List ℕ) (vertex : ℕ) (vertices : List ℕ) :
    numericFaceGaugeChargeIdProgram.run
      (faces, (vertex, vertices)) =
        faces.length + vertices.idxOf vertex := by
  simp [numericFaceGaugeChargeIdProgram]

/-- Prefix block ID, shifted past faces and vertex charges. -/
noncomputable def numericFaceGaugePrefixIdProgram :
    Program
      (List ℕ × (List ℕ × ((ℕ × ℕ) × List (ℕ × ℕ))))
      ℕ
      (prodBitEncoding LN
        (prodBitEncoding LN (prodBitEncoding NN LNN)))
      N := by
  let inputEncoding := prodBitEncoding LN
    (prodBitEncoding LN (prodBitEncoding NN LNN))
  let faces : Program _ _ inputEncoding LN :=
    projectFirst LN (prodBitEncoding LN (prodBitEncoding NN LNN))
  let tail : Program _ _ inputEncoding
      (prodBitEncoding LN (prodBitEncoding NN LNN)) :=
    projectSecond LN (prodBitEncoding LN (prodBitEncoding NN LNN))
  let vertices : Program _ _ inputEncoding LN :=
    (projectFirst LN (prodBitEncoding NN LNN)).comp tail
  let sitePair : Program _ _ inputEncoding (prodBitEncoding NN LNN) :=
    (projectSecond LN (prodBitEncoding NN LNN)).comp tail
  let faceCount : Program _ _ inputEncoding N :=
    (lengthFramedList N).comp faces
  let vertexCount : Program _ _ inputEncoding N :=
    (lengthFramedList N).comp vertices
  let siteIndex : Program _ _ inputEncoding N :=
    (firstIndexFramedList NN).comp sitePair
  exact add.comp
    ((add.comp (faceCount.fanout vertexCount)).fanout siteIndex)

/-- A prefix variable is numbered after the faces and vertices by the site's position. -/
@[simp] theorem numericFaceGaugePrefixIdProgram_run
    (faces vertices : List ℕ)
    (site : ℕ × ℕ) (sites : List (ℕ × ℕ)) :
    numericFaceGaugePrefixIdProgram.run
      (faces, (vertices, (site, sites))) =
        faces.length + vertices.length + sites.idxOf site := by
  simp [numericFaceGaugePrefixIdProgram]

end SymPlGH.Source
