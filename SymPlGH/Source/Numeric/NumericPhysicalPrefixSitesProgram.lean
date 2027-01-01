module

public import SymPlGH.Source.Numeric.NumericPhysicalFrontRowProgram
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid physical prefix sites

The public rotation table determines one canonical identifier per vertex.
For each such identifier, the selected-parent-dart table determines its
front row. Every front-row slot contributes one positive prefix count.
The entire printer is a composition of standard-TM2 programs on framed
lists and is total on malformed numeric inputs.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericPhysicalPrefixSitesProgram.N := natBitEncoding
open NumericPhysicalPrefixSitesProgram
abbrev NumericPhysicalPrefixSitesProgram.LN := listBitEncoding N
abbrev NumericPhysicalPrefixSitesProgram.NN := prodBitEncoding N N
abbrev NumericPhysicalPrefixSitesProgram.LNN := listBitEncoding NN
abbrev NumericPhysicalPrefixSitesProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalPrefixSitesProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) N
abbrev NumericPhysicalPrefixSitesProgram.Input := Header × List ℕ
abbrev NumericPhysicalPrefixSitesProgram.InputEncoding := prodBitEncoding HeaderEncoding LN

/-- Convert a zero-based front-row slot to its positive prefix count,
retaining the canonical vertex identifier. -/
noncomputable def numericPhysicalPrefixSiteClient :
    Program (ℕ × (ℕ × ℕ)) (ℕ × ℕ)
      (prodBitEncoding N NN) NN := by
  let vertex : Program _ _ _ N := projectFirst N NN
  let slot : Program _ _ _ NN := projectSecond N NN
  let index : Program _ _ _ N :=
    (projectFirst N N).comp slot
  exact vertex.fanout (successor.comp index)

/-- The site client records the vertex and the next index. -/
@[simp] theorem numericPhysicalPrefixSiteClient_run
    (vertex index dart : ℕ) :
    numericPhysicalPrefixSiteClient.run
      (vertex, (index, dart)) =
      (vertex, index + 1) :=
  rfl

/-- All positive prefix sites at one numbered physical vertex. -/
noncomputable def numericPhysicalPrefixSitesAtVertexProgram :
    Program (Header × (List ℕ × ℕ)) (List (ℕ × ℕ))
      (prodBitEncoding HeaderEncoding (prodBitEncoding LN N))
      LNN := by
  let inputEncoding :=
    prodBitEncoding HeaderEncoding (prodBitEncoding LN N)
  let header : Program _ _ inputEncoding HeaderEncoding :=
    projectFirst HeaderEncoding (prodBitEncoding LN N)
  let tail : Program _ _ inputEncoding (prodBitEncoding LN N) :=
    projectSecond HeaderEncoding (prodBitEncoding LN N)
  let vertex : Program _ _ inputEncoding N :=
    (projectSecond LN N).comp tail
  let frontRow : Program _ _ inputEncoding LN :=
    numericPhysicalFrontRowAtVertexProgram
  let indexed : Program _ _ inputEncoding LNN :=
    (enumerateFramedList N).comp frontRow
  exact (retainedWordRow numericPhysicalPrefixSiteClient).comp
    (vertex.fanout indexed)

/-- The prefix sites at a vertex are the pairs of the vertex with each position of its front row. -/
@[simp] theorem numericPhysicalPrefixSitesAtVertexProgram_run
    (header : Header) (rotation : List ℕ) (vertex : ℕ) :
    numericPhysicalPrefixSitesAtVertexProgram.run
      (header, (rotation, vertex)) =
    (numericPhysicalFrontRowAtVertexProgram.run
      (header, (rotation, vertex))).mapIdx
        (fun index _ => (vertex, index + 1)) := by
  simp [numericPhysicalPrefixSitesAtVertexProgram,
    numericPhysicalPrefixSiteClient,
    List.mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def]

/-- Enumerate all physical prefix sites from framed source tables. -/
noncomputable def numericPhysicalPrefixSitesProgram :
    Program Input (List (ℕ × ℕ)) InputEncoding LNN := by
  let rotation : Program _ _ InputEncoding LN :=
    projectSecond HeaderEncoding LN
  let representatives : Program _ _ InputEncoding LN :=
    numericVertexRepresentatives.comp rotation
  let client : Program (Input × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding InputEncoding N) LNN :=
    numericPhysicalPrefixSitesAtVertexProgram.comp
      (associateRightProduct HeaderEncoding LN N)
  let rows : Program _ _ InputEncoding (listBitEncoding LNN) :=
    (retainedWordRow client).comp
      ((Program.identity InputEncoding).fanout representatives)
  exact (flattenFramedList NN).comp rows

/-- The prefix sites are the prefix sites of all vertex representatives. -/
@[simp] theorem numericPhysicalPrefixSitesProgram_run
    (header : Header) (rotation : List ℕ) :
    numericPhysicalPrefixSitesProgram.run (header, rotation) =
    (numericVertexRepresentatives.run rotation).flatMap
      (fun vertex =>
        numericPhysicalPrefixSitesAtVertexProgram.run
          (header, (rotation, vertex))) := by
  simp [numericPhysicalPrefixSitesProgram,
    List.flatMap]

end SymPlGH.Source
