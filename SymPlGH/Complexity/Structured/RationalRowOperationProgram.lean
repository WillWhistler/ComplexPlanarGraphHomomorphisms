module

public import SymPlGH.Complexity.Structured.FiniteRationalVector
public import SymPlGH.Complexity.Structured.RationalListProduct
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid rational row arithmetic

The operations below are the arithmetic primitives for exact
Gaussian row reduction. A source row and a target row are framed
physical words. The target frames determine the result width;
missing source coordinates contribute zero.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalRowOperationProgram.Q := ratBitEncoding
open RationalRowOperationProgram
abbrev RationalRowOperationProgram.QL := listBitEncoding Q

/-- Total coordinate read with zero outside the physical row. -/
def rationalRowCoordinate (row : List ℚ) (index : ℕ) : ℚ :=
  row[index]?.getD 0

/-- Multiply every physical rational entry by one retained scalar. -/
noncomputable def rationalListScaleProgram :
    Program (ℚ × List ℚ) (List ℚ)
      (prodBitEncoding Q QL) QL :=
  retainedWordRow rationalMultiplication

/-- The program multiplies every entry of a row by the scalar. -/
@[simp] theorem rationalListScaleProgram_run
    (scalar : ℚ) (row : List ℚ) :
    rationalListScaleProgram.run (scalar, row) =
      row.map (scalar * ·) := rfl

/-- Print `target + scalar • source` entrywise. The target word
fixes the physical row width; the source can be shorter. -/
noncomputable def rationalListAxpyProgram :
    Program ((ℚ × List ℚ) × List ℚ) (List ℚ)
      (prodBitEncoding (prodBitEncoding Q QL) QL) QL := by
  let scaled := rationalListScaleProgram.comp
    (projectFirst (prodBitEncoding Q QL) QL)
  let target := projectSecond (prodBitEncoding Q QL) QL
  exact rationalListPairwiseAddition.comp
    (scaled.fanout target)

/-- The program adds the scalar times the source row to the target row, reading missing source
    entries as zero. -/
@[simp] theorem rationalListAxpyProgram_run
    (scalar : ℚ) (source target : List ℚ) :
    rationalListAxpyProgram.run ((scalar, source), target) =
      target.mapIdx fun index entry =>
        rationalRowCoordinate (source.map (scalar * ·)) index +
          entry := by
  simp [rationalListAxpyProgram, rationalRowCoordinate,
    rationalListPairwiseAddition_run]

/-- On rows of equal length `n`, row addition computes `target + scalar • source`. -/
theorem rationalListAxpyProgram_ofFn
    {n : ℕ} (scalar : ℚ)
    (source target : Fin n → ℚ) :
    rationalListAxpyProgram.run
        ((scalar, List.ofFn source), List.ofFn target) =
      List.ofFn fun i : Fin n =>
        target i + scalar * source i := by
  rw [rationalListAxpyProgram_run, List.mapIdx_eq_ofFn]
  simp [rationalRowCoordinate, List.map_ofFn, add_comm]

end SymPlGH.Complexity.Structured
