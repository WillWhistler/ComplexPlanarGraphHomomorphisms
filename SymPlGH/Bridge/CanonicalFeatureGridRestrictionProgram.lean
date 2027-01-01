module

public import SymPlGH.Bridge.Compact.CompactPivotPositionProgram
public import SymPlGH.Bridge.PhysicalActionMatrixVectorProgram
public import SymPlGH.Complexity.Structured.FixedCountVectorGrid
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Restrict a printed action grid to bounded feature coordinates

The direct action-table printer emits the complete fixed-dimensional
count-vector grid, while the compact basis uses only exponent rows
of total degree at most the unary bound. This module prints the
positions of the latter in the former and physically selects the
corresponding square subtable. Both selections are standard-TM2
operations; the changing grid is paid for by unary degree.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Print the occurrence of each canonical bounded-feature row in
the larger complete count-vector grid. -/
noncomputable def canonicalFeatureGridIndexProgram
    {C : Type} [Fintype C] [DecidableEq C] :
    Program ℕ (List ℕ)
      unaryNatBitEncoding (listBitEncoding natBitEncoding) := by
  let grid := fixedCountVectorGrid (Fintype.card C)
  let bounded := boundedFeatureCoordinateOrderProgram (C := C)
  exact compactPivotPositionProgram.comp
    (grid.fanout bounded)

/-- The feature grid index program lists the indices of the canonical feature grid. -/
@[simp] theorem canonicalFeatureGridIndexProgram_run
    {C : Type} [Fintype C] [DecidableEq C]
    (n : ℕ) :
    (canonicalFeatureGridIndexProgram (C := C)).run n =
      ((boundedFeatureCoordinateOrderProgram (C := C)).run n).map
        ((fixedCountVectorGrid (Fintype.card C)).run n).idxOf := by
  simp [canonicalFeatureGridIndexProgram]

/-- Read the supplied numeric row positions of a physical field
table. Absent indices yield an empty row so the program is total. -/
noncomputable def selectPhysicalFieldTableRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program (List ℕ × List (List P.K))
      (List (List P.K))
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (listBitEncoding (listBitEncoding P.bitEncoding)))
      (listBitEncoding (listBitEncoding P.bitEncoding)) := by
  let N := listBitEncoding natBitEncoding
  let R := listBitEncoding P.bitEncoding
  let T := listBitEncoding R
  exact (retainedWordRow
    ((selectFramedListGetD R []).comp (swapProduct T natBitEncoding))).comp
    (swapProduct N T)

/-- The selection program reads the table rows at the given indices. -/
@[simp] theorem selectPhysicalFieldTableRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (indices : List ℕ) (table : List (List P.K)) :
    (selectPhysicalFieldTableRowsProgram P).run
      (indices, table) =
        indices.map (fun index => table[index]?.getD []) := by
  simp [selectPhysicalFieldTableRowsProgram]

/-- Restrict both axes of a physical field table to the supplied
numeric positions, retaining their order. -/
noncomputable def restrictPhysicalFieldTableProgram
    {d : ℕ} (P : Presentation d) :
    Program (List ℕ × List (List P.K))
      (List (List P.K))
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (listBitEncoding (listBitEncoding P.bitEncoding)))
      (listBitEncoding (listBitEncoding P.bitEncoding)) := by
  let N := listBitEncoding natBitEncoding
  let T := listBitEncoding (listBitEncoding P.bitEncoding)
  let indices := projectFirst N T
  let rows := selectPhysicalFieldTableRowsProgram P
  exact (selectFieldPivotBlockProgram P).comp
    (indices.fanout rows)

/-- The restriction program keeps the rows and the columns of the table at the given indices. -/
@[simp] theorem restrictPhysicalFieldTableProgram_run
    {d : ℕ} (P : Presentation d)
    (indices : List ℕ) (table : List (List P.K)) :
    (restrictPhysicalFieldTableProgram P).run
      (indices, table) =
        indices.map (fun i =>
          indices.map (fun j =>
            (table[i]?.getD [])[j]?.getD 0)) := by
  simp [restrictPhysicalFieldTableProgram]

/-- A costed action table for one fixed generator, restricted to the
canonical bounded-feature order used by the compact basis. -/
noncomputable def canonicalRestrictedActionTableProgram
    {d : ℕ} (P : Presentation d)
    {X : Type} [Fintype X] [DecidableEq X]
    (G : Matrix X X P.K) :
    Program ℕ (List (List P.K))
      unaryNatBitEncoding
      (listBitEncoding (listBitEncoding P.bitEncoding)) := by
  let positions := canonicalFeatureGridIndexProgram (C := X × X)
  let grid := fixedMatrixActionGridTableProgram P G
    (canonicalMatrixCoordinates (X := X))
  exact (restrictPhysicalFieldTableProgram P).comp
    (positions.fanout grid)

/-- The restricted action table program computes the restricted action table. -/
@[simp] theorem canonicalRestrictedActionTableProgram_run
    {d : ℕ} (P : Presentation d)
    {X : Type} [Fintype X] [DecidableEq X]
    (G : Matrix X X P.K) (n : ℕ) :
    (canonicalRestrictedActionTableProgram P G).run n =
      let indices := (canonicalFeatureGridIndexProgram
        (C := X × X)).run n
      (restrictPhysicalFieldTableProgram P).run
        (indices,
          (fixedMatrixActionGridTableProgram P G
            (canonicalMatrixCoordinates (X := X))).run n) := by
  simp [canonicalRestrictedActionTableProgram]

/-- Physical height equals the number of canonical bounded features;
this follows directly from the selector's literal row shape. -/
theorem canonicalRestrictedActionTableProgram_height
    {d : ℕ} (P : Presentation d)
    {X : Type} [Fintype X] [DecidableEq X]
    (G : Matrix X X P.K) (n : ℕ) :
    ((canonicalRestrictedActionTableProgram P G).run n).length =
      (boundedFeatureCoordinateOrder (C := X × X) n).length := by
  rw [canonicalRestrictedActionTableProgram_run,
    restrictPhysicalFieldTableProgram_run]
  simp only [List.length_map,
    canonicalFeatureGridIndexProgram_run]
  simpa only [List.length_map] using
    (congrArg List.length
      (boundedFeatureCoordinateOrder_binaryRows (C := X × X) n)).symm

/-- Each restricted action row has the same canonical feature
width, even if an arbitrary printed grid cell were absent. -/
theorem canonicalRestrictedActionTableProgram_width
    {d : ℕ} (P : Presentation d)
    {X : Type} [Fintype X] [DecidableEq X]
    (G : Matrix X X P.K) (n : ℕ)
    (row : List P.K)
    (hrow : row ∈ (canonicalRestrictedActionTableProgram P G).run n) :
    row.length =
      (boundedFeatureCoordinateOrder (C := X × X) n).length := by
  rw [canonicalRestrictedActionTableProgram_run,
    restrictPhysicalFieldTableProgram_run] at hrow
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow
  simp only [List.length_map,
    canonicalFeatureGridIndexProgram_run]
  simpa only [List.length_map] using
    (congrArg List.length
      (boundedFeatureCoordinateOrder_binaryRows (C := X × X) n)).symm

end SymPlGH.Bridge
