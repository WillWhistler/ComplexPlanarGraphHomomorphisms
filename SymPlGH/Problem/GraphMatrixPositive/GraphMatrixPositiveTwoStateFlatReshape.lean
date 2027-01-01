module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafQueryRowProgram
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateHubQueryRowProgram
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateNodeRows
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FixedWidthFramedColumn
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid reshape of positive two-state answer grids

The checked graph's physical edge row pays for `m+1` row markers and
the fixed row width `2m+1`. The program splits any flat natural answer
list at these printed widths. Both degree-leaf and hub query writers
use exactly this row-major order. Short or surplus answer lists retain
the generic total `splitLengths` behavior.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixPositiveTwoStateFlatReshape.N := natBitEncoding
open GraphMatrixPositiveTwoStateFlatReshape
abbrev GraphMatrixPositiveTwoStateFlatReshape.NR := listBitEncoding N
abbrev GraphMatrixPositiveTwoStateFlatReshape.NG := listBitEncoding NR
abbrev GraphMatrixPositiveTwoStateFlatReshape.U := unaryNatBitEncoding
private abbrev NU := listBitEncoding unitBitEncoding

/-- One physical width marker for every outer edge-copy count. -/
noncomputable def positiveTwoStateRowWidthsProgram :
    Program Code (List ℕ) bitEncoding NR := by
  let dimensions := positiveTwoStateGridDimensionsProgram
  let m := (projectFirst U U).comp dimensions
  let twice := (projectSecond U U).comp dimensions
  let rowMarkers := unaryMarkers.comp (successorUnary.comp m)
  let width := unaryToBinary.comp (successorUnary.comp twice)
  exact (retainedWordRow
    (projectFirst N unitBitEncoding)).comp
      (width.fanout rowMarkers)

/-- Every row of the grid has width `2 * edges + 1`, and there are `edges + 1` rows. -/
@[simp] theorem positiveTwoStateRowWidthsProgram_run
    (source : Code) :
    positiveTwoStateRowWidthsProgram.run source =
      List.replicate ((edgesOfCode source).length + 1)
        (2 * (edgesOfCode source).length + 1) := by
  simp [positiveTwoStateRowWidthsProgram, unaryMarkers]

/-- Physically split a flat natural answer row into its rectangular
grid, while retaining the checked source for subsequent normalization. -/
noncomputable def positiveTwoStateNaturalFlatReshapeProgram :
    Program (Code × List ℕ) (Code × List (List ℕ))
      (prodBitEncoding bitEncoding NR)
      (prodBitEncoding bitEncoding NG) := by
  let E := prodBitEncoding bitEncoding NR
  let source : Program _ Code E bitEncoding :=
    projectFirst bitEncoding NR
  let flat : Program _ (List ℕ) E NR :=
    projectSecond bitEncoding NR
  let widths := positiveTwoStateRowWidthsProgram.comp source
  let rows := (splitLengthsFramedList N).comp (widths.fanout flat)
  exact source.fanout rows

/-- The reshape program cuts the flat answer list into rows of the grid widths. -/
@[simp] theorem positiveTwoStateNaturalFlatReshapeProgram_run
    (source : Code) (answers : List ℕ) :
    positiveTwoStateNaturalFlatReshapeProgram.run
        (source, answers) =
      (source,
        (List.replicate ((edgesOfCode source).length + 1)
          (2 * (edgesOfCode source).length + 1)).splitLengths
            answers) := by
  simp [positiveTwoStateNaturalFlatReshapeProgram]

/-- The exact row-major natural answer grid for any fixed two-state
matrix and checked query constructor. -/
noncomputable def positiveTwoStateOracleGrid
    (M : Fin 2 → Fin 2 → ℕ)
    (query : Code → ℕ → ℕ → Code)
    (source : Code) : List (List ℕ) :=
  List.ofFn fun k : Fin ((edgesOfCode source).length + 1) =>
    List.ofFn fun t : Fin (2 * (edgesOfCode source).length + 1) =>
      value M (query source k.val t.val)

/-- The oracle grid has one row more than the number of edges. -/
@[simp] theorem positiveTwoStateOracleGrid_length
    (M : Fin 2 → Fin 2 → ℕ)
    (query : Code → ℕ → ℕ → Code)
    (source : Code) :
    (positiveTwoStateOracleGrid M query source).length =
      (edgesOfCode source).length + 1 := by
  simp [positiveTwoStateOracleGrid]

/-- Every row of the oracle grid has length `2 * edges + 1`. -/
theorem positiveTwoStateOracleGrid_row_lengths
    (M : Fin 2 → Fin 2 → ℕ)
    (query : Code → ℕ → ℕ → Code)
    (source : Code) :
    ∀ row ∈ positiveTwoStateOracleGrid M query source,
      row.length = 2 * (edgesOfCode source).length + 1 := by
  intro row hrow
  simp only [positiveTwoStateOracleGrid, List.mem_ofFn] at hrow
  obtain ⟨k, rfl⟩ := hrow
  simp

private theorem ofFn_nat_eq_range_map {α : Type*}
    (count : ℕ) (f : ℕ → α) :
    List.ofFn (fun index : Fin count => f index.val) =
      (List.range count).map f := by
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]

/-- A row-major query list maps to the flattening of the semantic
rectangular oracle-answer grid. -/
theorem positiveTwoStateOracleGrid_flatten
    (M : Fin 2 → Fin 2 → ℕ)
    (query : Code → ℕ → ℕ → Code)
    (source : Code) :
    (((List.range ((edgesOfCode source).length + 1)).flatMap
      fun k =>
        (List.range (2 * (edgesOfCode source).length + 1)).map
          fun t => query source k t).map (value M)) =
      (positiveTwoStateOracleGrid M query source).flatten := by
  rw [List.flatMap_def, List.map_flatten]
  unfold positiveTwoStateOracleGrid
  rw [ofFn_nat_eq_range_map
    ((edgesOfCode source).length + 1)
    (fun k => List.ofFn fun t : Fin
      (2 * (edgesOfCode source).length + 1) =>
        value M (query source k t.val))]
  apply congrArg List.flatten
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  rw [ofFn_nat_eq_range_map
    (2 * (edgesOfCode source).length + 1)
    (fun t => value M (query source k t))]
  simp [List.map_map, Function.comp_def]

/-- Exact reshape for a complete row-major query family. -/
theorem positiveTwoStateNaturalFlatReshapeProgram_run_oracleGrid
    (M : Fin 2 → Fin 2 → ℕ)
    (query : Code → ℕ → ℕ → Code)
    (source : Code) :
    positiveTwoStateNaturalFlatReshapeProgram.run
      (source,
        ((List.range ((edgesOfCode source).length + 1)).flatMap
          fun k =>
            (List.range (2 * (edgesOfCode source).length + 1)).map
              fun t => query source k t).map (value M)) =
      (source, positiveTwoStateOracleGrid M query source) := by
  rw [positiveTwoStateNaturalFlatReshapeProgram_run,
    positiveTwoStateOracleGrid_flatten]
  rw [← positiveTwoStateOracleGrid_length M query source]
  rw [fixedWidth_splitLengths_flatten
    (positiveTwoStateOracleGrid M query source)
    (2 * (edgesOfCode source).length + 1)
    (positiveTwoStateOracleGrid_row_lengths M query source)]

/-- Degree-leaf answers reshape to the exact `k,t` natural grid. -/
theorem positiveTwoStateNaturalFlatReshapeProgram_degreeLeaf_oracleGrid
    (a b c : ℕ) (source : Code) :
    positiveTwoStateNaturalFlatReshapeProgram.run
      (source,
        (twoStateDegreeLeafQueryRowProgram.run source).map
          (value (positiveTwoStateMatrix a b c))) =
      (source,
        positiveTwoStateOracleGrid
          (positiveTwoStateMatrix a b c)
          twoStateDegreeLeafCode source) := by
  rw [twoStateDegreeLeafQueryRowProgram_run]
  exact positiveTwoStateNaturalFlatReshapeProgram_run_oracleGrid
    (positiveTwoStateMatrix a b c)
      twoStateDegreeLeafCode source

/-- Hub answers reshape to the exact `k,t` natural grid. -/
theorem positiveTwoStateNaturalFlatReshapeProgram_hub_oracleGrid
    (a b c : ℕ) (source : Code) :
    positiveTwoStateNaturalFlatReshapeProgram.run
      (source,
        (twoStateHubCodeRowProgram.run source).map
          (value (positiveTwoStateMatrix a b c))) =
      (source,
        positiveTwoStateOracleGrid
          (positiveTwoStateMatrix a b c)
          twoStateHubCode source) := by
  rw [twoStateHubCodeRowProgram_run]
  exact positiveTwoStateNaturalFlatReshapeProgram_run_oracleGrid
    (positiveTwoStateMatrix a b c)
      twoStateHubCode source

end SymPlGH.Problem.GraphMatrix
