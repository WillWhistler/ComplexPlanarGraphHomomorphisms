module

public import SymPlGH.Bridge.CanonicalFeatureGridRestrictionProgram
public import SymPlGH.Bridge.CanonicalPrintedCompactBasis

/-!
# Exact cells of the physically restricted action table

The bounded-feature order is a typed decode of the source-paid raw
row order. Its numeric positions in the larger exponent grid select
exactly the fixed generator's action coefficients. This identifies
every literal restricted cell with the canonical supplied table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A typed bounded feature's position in the canonical order gives
the grid index of its corresponding binary exponent row. -/
theorem canonicalFeatureGridIndexProgram_get
    {C : Type} [Fintype C] [DecidableEq C]
    (n : ℕ)
    (i : Fin (boundedFeatureCoordinateOrder (C := C) n).length) :
    ((canonicalFeatureGridIndexProgram (C := C)).run n)[i.val]? =
      some (((fixedCountVectorGrid (Fintype.card C)).run n).idxOf
        (boundedExponentBinaryCoordinates n
          ((boundedFeatureCoordinateOrder (C := C) n).get i))) := by
  rw [canonicalFeatureGridIndexProgram_run]
  rw [← boundedFeatureCoordinateOrder_binaryRows]
  simp [List.getElem?_map, i.isLt]

private theorem getD_nested_of_bind_some
    {α : Type} [Zero α]
    (table : List (List α)) (i j : ℕ) (value : α)
    (h : (table[i]?).bind (fun row => row[j]?) = some value) :
    ((table[i]?.getD [])[j]?).getD 0 = value := by
  cases hrow : table[i]? with
  | none => simp [hrow] at h
  | some row =>
      simp only [hrow, Option.bind_some] at h
      simpa [hrow, h]

/-- The printed bounded-square cell is exactly the direct generator
action coefficient used by the compact basis. -/
theorem canonicalRestrictedActionTableProgram_cell
    {d : ℕ} (P : Presentation d)
    {X : Type} [Fintype X] [DecidableEq X]
    (G : Matrix X X P.K) (n : ℕ)
    (i j : Fin (boundedFeatureCoordinateOrder (C := X × X) n).length) :
    ((((canonicalRestrictedActionTableProgram P G).run n)[i.val]?).getD
      [])[j.val]?.getD 0 =
        directBoundedMatrixActionEntry
          (canonicalMatrixCoordinates (X := X)) n G
          ((boundedFeatureCoordinateOrder (C := X × X) n).get i)
          ((boundedFeatureCoordinateOrder (C := X × X) n).get j) := by
  let source := (boundedFeatureCoordinateOrder (C := X × X) n).get i
  let target := (boundedFeatureCoordinateOrder (C := X × X) n).get j
  let grid := (fixedMatrixActionGridTableProgram P G
    (canonicalMatrixCoordinates (X := X))).run n
  let positions := (canonicalFeatureGridIndexProgram
    (C := X × X)).run n
  have hi := canonicalFeatureGridIndexProgram_get (C := X × X) n i
  have hj := canonicalFeatureGridIndexProgram_get (C := X × X) n j
  have hcell := fixedMatrixActionGridTableProgram_cell P G
    (canonicalMatrixCoordinates (X := X)) n source target
  have hvalue := getD_nested_of_bind_some grid
    (((fixedCountVectorGrid (Fintype.card (X × X))).run n).idxOf
      (boundedExponentBinaryCoordinates n source))
    (((fixedCountVectorGrid (Fintype.card (X × X))).run n).idxOf
      (boundedExponentBinaryCoordinates n target))
    (directBoundedMatrixActionEntry
      (canonicalMatrixCoordinates (X := X)) n G source target)
    hcell
  rw [canonicalRestrictedActionTableProgram_run,
    restrictPhysicalFieldTableProgram_run]
  simp only [List.getElem?_map, hi, hj,
    Option.map_some, Option.getD_some]
  exact hvalue

/-- The same literal cell agrees with the certified supplied action
matrix for the fixed generator palette. -/
theorem canonicalRestrictedActionTableProgram_supplied_cell
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (generators : A → Matrix X X P.K)
    (a : A) (n : ℕ)
    (i j : Fin (boundedFeatureCoordinateOrder (C := X × X) n).length) :
    ((((canonicalRestrictedActionTableProgram P
        (generators a)).run n)[i.val]?).getD [])[j.val]?.getD 0 =
      (canonicalPrintedActionTable P generators n).entries a
        ((boundedFeatureCoordinateOrder (C := X × X) n).get i)
        ((boundedFeatureCoordinateOrder (C := X × X) n).get j) := by
  rw [canonicalRestrictedActionTableProgram_cell]
  change directBoundedMatrixActionEntry
      (canonicalMatrixCoordinates (X := X)) n (generators a) _ _ =
    printedBoundedMatrixActionTable P (generators a)
      (canonicalMatrixCoordinates (X := X)) n _ _
  rw [printedBoundedMatrixActionTable_eq_direct]
  rfl

end SymPlGH.Bridge
