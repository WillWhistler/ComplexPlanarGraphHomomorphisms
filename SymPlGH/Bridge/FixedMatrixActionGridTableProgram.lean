module

public import SymPlGH.Bridge.FixedMatrixActionPublicEntryProgram
public import SymPlGH.Complexity.Structured.FixedCountVectorGrid
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid grid table for a fixed matrix generator

The full fixed-dimensional exponent grid is polynomial in its unary
degree bound. It may include rows of total degree above the bound;
the canonical bounded feature rows occur in the grid. Two nested
retained-row machines evaluate the public entry producer for every
ordered pair, yielding a physical table of field values. The table's
canonical bounded cells equal the direct action coefficients.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {X : Type} [Fintype X] [DecidableEq X]

/-- One source row produces all target columns of the fixed exponent
grid. The source exponent row remains binary; the degree is unary. -/
noncomputable def fixedMatrixActionGridRowProgram
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X)) :
    Program (List ℕ × ℕ) (List P.K)
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding)
      (listBitEncoding P.bitEncoding) := by
  let N := listBitEncoding natBitEncoding
  let U := unaryNatBitEncoding
  let I := prodBitEncoding N U
  let bound := projectSecond N U
  let targets := (fixedCountVectorGrid
    (Fintype.card (X × X))).comp bound
  let entry := fixedMatrixActionPublicEntryProgram
    P G coordinates
  exact (retainedWordRow entry).comp
    ((Program.identity I).fanout targets)

/-- The grid row program computes one row of the action grid. -/
@[simp] theorem fixedMatrixActionGridRowProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X))
    (source : List ℕ) (n : ℕ) :
    (fixedMatrixActionGridRowProgram P G coordinates).run
      (source, n) =
    ((fixedCountVectorGrid (Fintype.card (X × X))).run n).map
      (fun target =>
        (fixedMatrixActionPublicEntryProgram P G coordinates).run
          ((source, n), target)) := by
  simp [fixedMatrixActionGridRowProgram]

/-- A complete rectangular table over the fixed exponent grid,
printed by two nested standard-TM2 retained-row loops. The only
varying source input is the unary degree bound. -/
noncomputable def fixedMatrixActionGridTableProgram
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X)) :
    Program ℕ (List (List P.K))
      unaryNatBitEncoding
      (listBitEncoding (listBitEncoding P.bitEncoding)) := by
  let U := unaryNatBitEncoding
  let N := listBitEncoding natBitEncoding
  let sources := fixedCountVectorGrid (Fintype.card (X × X))
  let row := (fixedMatrixActionGridRowProgram
    P G coordinates).comp (swapProduct U N)
  exact (retainedWordRow row).comp
    ((Program.identity U).fanout sources)

/-- The grid table program computes the action grid table. -/
@[simp] theorem fixedMatrixActionGridTableProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X)) (n : ℕ) :
    (fixedMatrixActionGridTableProgram P G coordinates).run n =
    let grid := (fixedCountVectorGrid
      (Fintype.card (X × X))).run n
    grid.map (fun source =>
      grid.map (fun target =>
        (fixedMatrixActionPublicEntryProgram P G coordinates).run
          ((source, n), target))) := by
  simp [fixedMatrixActionGridTableProgram,
    fixedMatrixActionGridRowProgram_run]

omit [DecidableEq X] in
/-- Every canonical bounded feature exponent is a row of the full
source-paid grid. -/
theorem boundedExponentBinaryCoordinates_mem_grid
    (n : ℕ) (s : BoundedMonomialExponent (X × X) n) :
    boundedExponentBinaryCoordinates n s ∈
      (fixedCountVectorGrid (Fintype.card (X × X))).run n := by
  apply fixedCountVectorGrid_mem_of_bounded
  · exact boundedExponentBinaryCoordinates_length n s
  · intro value hvalue
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hvalue
    exact Nat.le_of_lt_succ
      (s.1 ((Fintype.equivFin (X × X)).symm i)).isLt

/-- The grid table's cell at the canonical source and target row
indices contains the exact direct action coefficient. -/
theorem fixedMatrixActionGridTableProgram_cell
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X)) (n : ℕ)
    (source target : BoundedMonomialExponent (X × X) n) :
    (((fixedMatrixActionGridTableProgram P G coordinates).run n)[
      ((fixedCountVectorGrid (Fintype.card (X × X))).run n).idxOf
        (boundedExponentBinaryCoordinates n source)]?).bind
        (fun row => row[
          ((fixedCountVectorGrid (Fintype.card (X × X))).run n).idxOf
            (boundedExponentBinaryCoordinates n target)]?) =
      some (directBoundedMatrixActionEntry coordinates n G
        source target) := by
  let grid := (fixedCountVectorGrid
    (Fintype.card (X × X))).run n
  have hsource : boundedExponentBinaryCoordinates n source ∈ grid :=
    boundedExponentBinaryCoordinates_mem_grid n source
  have htarget : boundedExponentBinaryCoordinates n target ∈ grid :=
    boundedExponentBinaryCoordinates_mem_grid n target
  rw [fixedMatrixActionGridTableProgram_run]
  dsimp [grid] at hsource htarget
  simp only [List.getElem?_map,
    List.getElem?_idxOf hsource,
    List.getElem?_idxOf htarget,
    Option.map_some, Option.bind_some]
  exact congrArg some (fixedMatrixActionPublicEntryProgram_run
    P G coordinates n source target)

end SymPlGH.Bridge
