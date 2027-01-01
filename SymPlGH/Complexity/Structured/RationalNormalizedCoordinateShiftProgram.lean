module

public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.RationalNormalization

/-!
# Source-paid normalized coordinate shift

For a physically framed rational equality source, a binary column
index, and a rational threshold `δ`, the standard TM2 copies the
matrix and prints `(bᵢ - δ Aᵢⱼ) / (1 - δ)` for each physical RHS
entry. An absent column entry is read as zero. A typed readout for
rectangular finite matrices is proved in the bridge module.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedCoordinateShiftProgram.Q := ratBitEncoding
open RationalNormalizedCoordinateShiftProgram
abbrev RationalNormalizedCoordinateShiftProgram.QL := listBitEncoding Q
abbrev RationalNormalizedCoordinateShiftProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedCoordinateShiftProgram.N := natBitEncoding
abbrev RationalNormalizedCoordinateShiftProgram.System := prodBitEncoding QLL QL
abbrev RationalNormalizedCoordinateShiftProgram.Control := prodBitEncoding N Q
abbrev RationalNormalizedCoordinateShiftProgram.Input := prodBitEncoding System Control
abbrev RationalNormalizedCoordinateShiftProgram.Retained := prodBitEncoding Q Q
abbrev RationalNormalizedCoordinateShiftProgram.Entry := prodBitEncoding Q Q
abbrev RationalNormalizedCoordinateShiftProgram.CellInput := prodBitEncoding Retained Entry

/-- One rational RHS entry after the coordinate shift. -/
noncomputable def rationalNormalizedCoordinateShiftCellProgram :
    Program ((ℚ × ℚ) × (ℚ × ℚ)) ℚ CellInput Q := by
  let control := projectFirst Retained Entry
  let cell := projectSecond Retained Entry
  let delta := (projectFirst Q Q).comp control
  let denominator := (projectSecond Q Q).comp control
  let rhs := (projectFirst Q Q).comp cell
  let coefficient := (projectSecond Q Q).comp cell
  let numerator := rationalSubtraction.comp
    (rhs.fanout (rationalMultiplication.comp
      (delta.fanout coefficient)))
  exact rationalDivision.comp
    (numerator.fanout denominator)

/-- The cell program computes `(b - δ a) / denominator`. -/
@[simp] theorem rationalNormalizedCoordinateShiftCellProgram_run
    (delta denominator rhs coefficient : ℚ) :
    rationalNormalizedCoordinateShiftCellProgram.run
      ((delta, denominator), (rhs, coefficient)) =
        (rhs - delta * coefficient) / denominator := by
  simp [rationalNormalizedCoordinateShiftCellProgram]

/-- Produce the shifted RHS from the physical source rows, RHS list,
column index, and threshold. The output matrix is the input matrix. -/
noncomputable def rationalNormalizedCoordinateShiftProgram :
    Program ((List (List ℚ) × List ℚ) × (ℕ × ℚ))
      (List (List ℚ) × List ℚ) Input System := by
  let source := projectFirst System Control
  let control := projectSecond System Control
  let rows := (projectFirst QLL QL).comp source
  let rhs := (projectSecond QLL QL).comp source
  let column := (projectFirst N Q).comp control
  let delta := (projectSecond N Q).comp control
  let values := rationalColumnProgram.comp
    (rows.fanout column)
  let cells := (zipFramedListsWithDefault Q Q 0).comp
    (rhs.fanout values)
  let one := constant Input Q 1
  let denominator := rationalSubtraction.comp
    (one.fanout delta)
  let shifted := (retainedWordRow
    rationalNormalizedCoordinateShiftCellProgram).comp
      ((delta.fanout denominator).fanout cells)
  exact rows.fanout shifted

/-- The program keeps the matrix and replaces each right-hand side `bᵢ` by `(bᵢ - δ Aᵢⱼ) / (1 - δ)`
    for the given column `j`. -/
@[simp] theorem rationalNormalizedCoordinateShiftProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (column : ℕ) (delta : ℚ) :
    rationalNormalizedCoordinateShiftProgram.run
      ((rows, rhs), (column, delta)) =
        (rows,
          rhs.mapIdx fun row value =>
            (value - delta *
              (rows[row]?.getD [])[column]?.getD 0) /
              (1 - delta)) := by
  simp only [rationalNormalizedCoordinateShiftProgram,
    Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run,
    constant_run, rationalSubtraction_run,
    rationalColumnProgram_run,
    zipFramedListsWithDefault_run,
    retainedWordRow_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext row
  simp [rationalNormalizedCoordinateShiftCellProgram_run,
    List.getElem?_map]
  by_cases h : (row : ℕ) < rows.length
  · simp [List.getElem?_eq_getElem h]
  · simp [List.getElem?_eq_none (not_lt.mp h)]

end SymPlGH.Complexity.Structured
