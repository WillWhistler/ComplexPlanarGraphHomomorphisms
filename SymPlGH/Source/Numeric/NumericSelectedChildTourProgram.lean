module

public import SymPlGH.Source.Numeric.NumericOrbitTourProgram
public import SymPlGH.Complexity.Structured.NumericSelectedChild
public import SymPlGH.Complexity.Structured.FramedListDropLast

/-!
# Costed child scan along a numeric rotation tour

The source rotation row pays for the orbit tour. A nonroot row drops
its final parent dart, while a root row retains every dart. The
selected-child scan reads the same three numeric context tables in
both cases.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericSelectedChildTourProgram := natBitEncoding
abbrev LN_numericSelectedChildTourProgram := listBitEncoding N_numericSelectedChildTourProgram
abbrev Rows_numericSelectedChildTourProgram := (List ℕ × List ℕ) × (List ℕ × ℕ)
abbrev RowsEncoding_numericSelectedChildTourProgram :=
  prodBitEncoding (prodBitEncoding LN_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram)
    (prodBitEncoding LN_numericSelectedChildTourProgram N_numericSelectedChildTourProgram)
abbrev TourEncoding := prodBitEncoding LN_numericSelectedChildTourProgram N_numericSelectedChildTourProgram
abbrev InputEncoding_numericSelectedChildTourProgram :=
  prodBitEncoding RowsEncoding_numericSelectedChildTourProgram TourEncoding

/-- Full root rotation tour followed by selected-child scanning. -/
noncomputable def numericRootSelectedChildrenTourProgram :
    Program (Rows_numericSelectedChildTourProgram × (List ℕ × ℕ)) (List ℕ)
      InputEncoding_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram := by
  let context : Program _ _ InputEncoding_numericSelectedChildTourProgram RowsEncoding_numericSelectedChildTourProgram :=
    projectFirst RowsEncoding_numericSelectedChildTourProgram TourEncoding
  let tourInput : Program _ _ InputEncoding_numericSelectedChildTourProgram TourEncoding :=
    projectSecond RowsEncoding_numericSelectedChildTourProgram TourEncoding
  let tour : Program _ _ InputEncoding_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram :=
    numericOrbitTourProgram.comp tourInput
  exact numericSelectedChildrenOnRowProgram.comp
    (context.fanout tour)

/-- The root children are the selected children along the orbit tour. -/
@[simp] theorem numericRootSelectedChildrenTourProgram_run
    (context : Rows_numericSelectedChildTourProgram) (rotation : List ℕ) (start : ℕ) :
    numericRootSelectedChildrenTourProgram.run
      (context, (rotation, start)) =
      (numericOrbitTour rotation start).filterMap
        (fun dart => numericSelectedChildAt
          (context, dart)) := by
  simp [numericRootSelectedChildrenTourProgram]

/-- Parent-last nonroot tour with its final parent dart removed. -/
noncomputable def numericNonrootSelectedChildrenTourProgram :
    Program (Rows_numericSelectedChildTourProgram × (List ℕ × ℕ)) (List ℕ)
      InputEncoding_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram := by
  let context : Program _ _ InputEncoding_numericSelectedChildTourProgram RowsEncoding_numericSelectedChildTourProgram :=
    projectFirst RowsEncoding_numericSelectedChildTourProgram TourEncoding
  let tourInput : Program _ _ InputEncoding_numericSelectedChildTourProgram TourEncoding :=
    projectSecond RowsEncoding_numericSelectedChildTourProgram TourEncoding
  let tour : Program _ _ InputEncoding_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram :=
    numericOrbitTourProgram.comp tourInput
  let children : Program _ _ InputEncoding_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram :=
    (dropLastFramedList N_numericSelectedChildTourProgram).comp tour
  exact numericSelectedChildrenOnRowProgram.comp
    (context.fanout children)

/-- The nonroot children are the selected children along the orbit tour without its last entry. -/
@[simp] theorem numericNonrootSelectedChildrenTourProgram_run
    (context : Rows_numericSelectedChildTourProgram) (rotation : List ℕ) (start : ℕ) :
    numericNonrootSelectedChildrenTourProgram.run
      (context, (rotation, start)) =
      (numericOrbitTour rotation start).dropLast.filterMap
        (fun dart => numericSelectedChildAt
          (context, dart)) := by
  simp [numericNonrootSelectedChildrenTourProgram]

/-- Compute the nonroot tour start from the selected parent dart,
the physical pairing table, and the physical rotation table. The
input supplies the canonical vertex identifier, not a precomputed
start position. -/
noncomputable def numericNonrootSelectedChildrenAtVertexProgram :
    Program (Rows_numericSelectedChildTourProgram × (List ℕ × ℕ)) (List ℕ)
      InputEncoding_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram := by
  let context : Program _ _ InputEncoding_numericSelectedChildTourProgram RowsEncoding_numericSelectedChildTourProgram :=
    projectFirst RowsEncoding_numericSelectedChildTourProgram TourEncoding
  let tourInput : Program _ _ InputEncoding_numericSelectedChildTourProgram TourEncoding :=
    projectSecond RowsEncoding_numericSelectedChildTourProgram TourEncoding
  let pair_rows : Program _ _ InputEncoding_numericSelectedChildTourProgram
      (prodBitEncoding LN_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram) :=
    (projectFirst (prodBitEncoding LN_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram)
      (prodBitEncoding LN_numericSelectedChildTourProgram N_numericSelectedChildTourProgram)).comp context
  let rootRows : Program _ _ InputEncoding_numericSelectedChildTourProgram
      (prodBitEncoding LN_numericSelectedChildTourProgram N_numericSelectedChildTourProgram) :=
    (projectSecond (prodBitEncoding LN_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram)
      (prodBitEncoding LN_numericSelectedChildTourProgram N_numericSelectedChildTourProgram)).comp context
  let pairings : Program _ _ InputEncoding_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram :=
    (projectFirst LN_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram).comp pair_rows
  let selectedDarts : Program _ _ InputEncoding_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram :=
    (projectFirst LN_numericSelectedChildTourProgram N_numericSelectedChildTourProgram).comp rootRows
  let rotation : Program _ _ InputEncoding_numericSelectedChildTourProgram LN_numericSelectedChildTourProgram :=
    (projectFirst LN_numericSelectedChildTourProgram N_numericSelectedChildTourProgram).comp tourInput
  let vertex : Program _ _ InputEncoding_numericSelectedChildTourProgram N_numericSelectedChildTourProgram :=
    (projectSecond LN_numericSelectedChildTourProgram N_numericSelectedChildTourProgram).comp tourInput
  let selected : Program _ _ InputEncoding_numericSelectedChildTourProgram N_numericSelectedChildTourProgram :=
    (selectFramedListGetD N_numericSelectedChildTourProgram 0).comp
      (vertex.fanout selectedDarts)
  let paired : Program _ _ InputEncoding_numericSelectedChildTourProgram N_numericSelectedChildTourProgram :=
    (selectFramedListGetD N_numericSelectedChildTourProgram 0).comp
      (selected.fanout pairings)
  let start : Program _ _ InputEncoding_numericSelectedChildTourProgram N_numericSelectedChildTourProgram :=
    (selectFramedListGetD N_numericSelectedChildTourProgram 0).comp
      (paired.fanout rotation)
  exact numericNonrootSelectedChildrenTourProgram.comp
    (context.fanout (rotation.fanout start))

/-- The children of a nonroot vertex are taken along the tour from the rotation of the mate of its
    selected dart. -/
@[simp] theorem numericNonrootSelectedChildrenAtVertexProgram_run
    (context : Rows_numericSelectedChildTourProgram) (rotation : List ℕ) (vertex : ℕ) :
    numericNonrootSelectedChildrenAtVertexProgram.run
      (context, (rotation, vertex)) =
      numericNonrootSelectedChildrenTourProgram.run
        (context, (rotation,
          rotation.getD
            (context.1.1.getD
              (context.2.1.getD vertex 0) 0) 0)) := by
  simp [numericNonrootSelectedChildrenAtVertexProgram]

end SymPlGH.Source
