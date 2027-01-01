module

public import SymPlGH.Statement.Relabel
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Finite machine for explicitly encoded edge relabeling

A permutation of `Fin e` is represented by the length-`e` list of its image
indices. The machine performs total, defaulted lookups on arbitrary numeric
tables. The certified input subtype guarantees that the resulting raw code is
exactly `RawCode.renameEdges` for the represented permutation.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev imageListEncoding := listBitEncoding natBitEncoding

/-- An unchecked numeric edge reference is mapped by a table, defaulting to
zero if the table is short. -/
def numericImage (images : List ℕ) (edge : ℕ) : ℕ :=
  images[edge]?.getD 0

/-- Apply a numeric image table to every port of one ordered row. -/
def NumericRow.relabel (images : List ℕ) (row : NumericRow) : NumericRow :=
  (row.1, row.2.map (numericImage images))

/-- Apply the same image table to both vertex classes. -/
def NumericCode.relabel (images : List ℕ) (code : NumericCode) : NumericCode :=
  (code.1,
    (code.2.1.map (NumericRow.relabel images),
      code.2.2.map (NumericRow.relabel images)))

/-- The finite framed-list selector supplies total numeric edge
lookup after exchanging its two input fields. -/
noncomputable def numericImageProgram :
    Program (List ℕ × ℕ) ℕ
      (prodBitEncoding imageListEncoding natBitEncoding)
      natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    (swapProduct imageListEncoding natBitEncoding)

/-- Retain a row label and map its ordered edge list through the table. -/
noncomputable def numericRowRelabelProgram :
    Program (List ℕ × NumericRow) NumericRow
      (prodBitEncoding imageListEncoding numericRowBitEncoding)
      numericRowBitEncoding := by
  let getImages :=
    projectFirst imageListEncoding numericRowBitEncoding
  let getRow :=
    projectSecond imageListEncoding numericRowBitEncoding
  let get_label :=
    (projectFirst natBitEncoding
      (listBitEncoding natBitEncoding)).comp getRow
  let getPorts :=
    (projectSecond natBitEncoding
      (listBitEncoding natBitEncoding)).comp getRow
  let relabelPorts :=
    (retainedWordRow numericImageProgram).comp
      (getImages.fanout getPorts)
  exact (get_label.fanout relabelPorts).transport
    (fun input => input.2.relabel input.1)
    (fun input => by
      rcases input with ⟨images, ⟨label, ports⟩⟩
      simp [getImages, getRow, get_label, getPorts,
        relabelPorts, numericImageProgram,
        NumericRow.relabel, numericImage])

/-- Map the row transform over a complete side, retaining the image table. -/
noncomputable def numericRowsRelabelProgram :
    Program (List ℕ × List NumericRow) (List NumericRow)
      (prodBitEncoding imageListEncoding
        (listBitEncoding numericRowBitEncoding))
      (listBitEncoding numericRowBitEncoding) :=
  retainedWordRow numericRowRelabelProgram

/-- Both ordered row lists are transformed while the edge count is copied. -/
noncomputable def numericCodeRelabelProgram :
    Program (List ℕ × NumericCode) NumericCode
      (prodBitEncoding imageListEncoding numericCodeBitEncoding)
      numericCodeBitEncoding := by
  let getImages :=
    projectFirst imageListEncoding numericCodeBitEncoding
  let getCode :=
    projectSecond imageListEncoding numericCodeBitEncoding
  let getCount := numericCountProgram.comp getCode
  let left := numericRowsRelabelProgram.comp
    (getImages.fanout ((numericSideProgram false).comp getCode))
  let right := numericRowsRelabelProgram.comp
    (getImages.fanout ((numericSideProgram true).comp getCode))
  exact (getCount.fanout (left.fanout right)).transport
    (fun input => input.2.relabel input.1)
    (fun input => by
      rcases input with
        ⟨images, ⟨count, ⟨leftRows, rightRows⟩⟩⟩
      simp [getImages, getCode, getCount, left, right,
        numericRowsRelabelProgram, numericRowRelabelProgram,
        numericSideProgram, numericCountProgram,
        NumericCode.relabel, NumericRow.relabel])

/-- A statement code and an explicit table of the images of all its edge
indices. The certificate says that the table represents a permutation. -/
structure RawRelabelRequest where
  code : RawCode
  images : List ℕ
  valid :
    ∃ rename : Equiv.Perm (Fin code.edgeCount),
      images = List.ofFn (fun edge : Fin code.edgeCount =>
        (rename edge).val)

/-- The represented permutation is unique; choosing it only supplies a
convenient mathematical specification of the machine's result. -/
noncomputable def RawRelabelRequest.permutation
    (input : RawRelabelRequest) :
    Equiv.Perm (Fin input.code.edgeCount) :=
  Classical.choose input.valid

/-- The code of a relabel request with its edges renamed by the requested permutation. -/
noncomputable def RawRelabelRequest.relabel
    (input : RawRelabelRequest) : RawCode :=
  input.code.renameEdges input.permutation

/-- The numeric image reads the renamed edge. -/
theorem numericImage_ofFn {e : ℕ}
    (rename : Equiv.Perm (Fin e)) (edge : Fin e) :
    numericImage
        (List.ofFn (fun index : Fin e => (rename index).val))
        edge.val = (rename edge).val := by
  simp [numericImage]

/-- An image table determines at most one edge permutation. -/
theorem edgePermutation_unique_of_images {e : ℕ}
    (images : List ℕ)
    (first second : Equiv.Perm (Fin e))
    (hfirst : images = List.ofFn
      (fun edge : Fin e => (first edge).val))
    (hsecond : images = List.ofFn
      (fun edge : Fin e => (second edge).val)) :
    first = second := by
  apply Equiv.ext
  intro edge
  apply Fin.ext
  calc
    (first edge).val = numericImage images edge.val := by
      rw [hfirst]
      exact (numericImage_ofFn first edge).symm
    _ = (second edge).val := by
      rw [hsecond]
      exact numericImage_ofFn second edge

/-- Encode a mathematical edge permutation by its concrete image table. -/
def RawRelabelRequest.ofPermutation
    (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    RawRelabelRequest where
  code := code
  images := List.ofFn
    (fun edge : Fin code.edgeCount => (rename edge).val)
  valid := ⟨rename, rfl⟩

/-- The permutation of a request built from a permutation is that permutation. -/
theorem RawRelabelRequest.permutation_ofPermutation
    (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (RawRelabelRequest.ofPermutation code rename).permutation =
      rename := by
  apply edgePermutation_unique_of_images
    (RawRelabelRequest.ofPermutation code rename).images
  · exact Classical.choose_spec
      (RawRelabelRequest.ofPermutation code rename).valid
  · rfl

/-- The relabel request of a permutation renames the edges. -/
@[simp] theorem RawRelabelRequest.relabel_ofPermutation
    (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (RawRelabelRequest.ofPermutation code rename).relabel =
      code.renameEdges rename := by
  rw [RawRelabelRequest.relabel,
    RawRelabelRequest.permutation_ofPermutation]
  rfl

/-- Renaming edges relabels the numeric row. -/
theorem row_toNumeric_renameEdges {e : ℕ}
    (rename : Equiv.Perm (Fin e)) (row : Row e) :
    (row.mapEdges rename).toNumeric =
      row.toNumeric.relabel
        (List.ofFn (fun edge : Fin e => (rename edge).val)) := by
  simp [Row.toNumeric, Row.mapEdges, NumericRow.relabel,
    List.map_map, Function.comp_def, numericImage_ofFn]

/-- The numeric form of a renamed code is the relabelled numeric form. -/
theorem rawCode_toNumeric_renameEdges (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (code.renameEdges rename).toNumeric =
      code.toNumeric.relabel
        (List.ofFn (fun edge : Fin code.edgeCount =>
          (rename edge).val)) := by
  simp [RawCode.toNumeric, RawCode.renameEdges,
    NumericCode.relabel, List.map_map, Function.comp_def,
    row_toNumeric_renameEdges]

end SymPlGH.Statement
