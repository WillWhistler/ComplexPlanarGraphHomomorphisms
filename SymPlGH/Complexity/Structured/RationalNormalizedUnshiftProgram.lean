module

public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Source-paid inverse coordinate shift

From a rational threshold, a physical selected-coordinate index, and
a framed rational vector, the standard TM2 prints
`(1 - δ) yₖ + (if k = selected then δ else 0)` in the input vector's
coordinate order. The program is total for malformed indices and all
rational thresholds; feasibility transfer has separate hypotheses.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedUnshiftProgram.Q := ratBitEncoding
open RationalNormalizedUnshiftProgram
abbrev RationalNormalizedUnshiftProgram.QL := listBitEncoding Q
abbrev RationalNormalizedUnshiftProgram.N := natBitEncoding
abbrev RationalNormalizedUnshiftProgram.Control := prodBitEncoding Q N
abbrev RationalNormalizedUnshiftProgram.Input := prodBitEncoding Control QL
abbrev ScalarControl := prodBitEncoding Q Q
abbrev RationalNormalizedUnshiftProgram.Retained := prodBitEncoding ScalarControl N
abbrev RationalNormalizedUnshiftProgram.Indexed := prodBitEncoding N Q
abbrev RationalNormalizedUnshiftProgram.CellInput := prodBitEncoding Retained Indexed

/-- One physical coordinate of the inverse shift. -/
noncomputable def rationalNormalizedUnshiftCellProgram :
    Program (((ℚ × ℚ) × ℕ) × (ℕ × ℚ)) ℚ
      CellInput Q := by
  let retained := projectFirst Retained Indexed
  let indexed := projectSecond Retained Indexed
  let scalars := (projectFirst ScalarControl N).comp retained
  let target := (projectSecond ScalarControl N).comp retained
  let delta := (projectFirst Q Q).comp scalars
  let scale := (projectSecond Q Q).comp scalars
  let index := (projectFirst N Q).comp indexed
  let value := (projectSecond N Q).comp indexed
  let selected := equal.comp (index.fanout target)
  let zero := constant CellInput Q 0
  let spike := (selectByBool Q).comp
    (selected.fanout (delta.fanout zero))
  let scaled := rationalMultiplication.comp
    (scale.fanout value)
  exact rationalAddition.comp (scaled.fanout spike)

/-- The cell program computes `scale · value` plus `δ` at the target index. -/
@[simp] theorem rationalNormalizedUnshiftCellProgram_run
    (delta scale : ℚ) (target index : ℕ) (value : ℚ) :
    rationalNormalizedUnshiftCellProgram.run
      (((delta, scale), target), (index, value)) =
        scale * value + (if index = target then delta else 0) := by
  simp [rationalNormalizedUnshiftCellProgram]

/-- Print the full inverse-shifted rational vector from physical
coordinate frames. -/
noncomputable def rationalNormalizedUnshiftProgram :
    Program ((ℚ × ℕ) × List ℚ) (List ℚ)
      Input QL := by
  let control := projectFirst Control QL
  let values := projectSecond Control QL
  let delta := (projectFirst Q N).comp control
  let target := (projectSecond Q N).comp control
  let one := constant Input Q 1
  let scale := rationalSubtraction.comp (one.fanout delta)
  let retained := (delta.fanout scale).fanout target
  exact (indexedRetainedWordRow
    rationalNormalizedUnshiftCellProgram).comp
      (retained.fanout values)

/-- The program sends `y` to `(1 - δ) y + δ eₖ`, where `k` is the selected coordinate. -/
@[simp] theorem rationalNormalizedUnshiftProgram_run
    (delta : ℚ) (target : ℕ) (values : List ℚ) :
    rationalNormalizedUnshiftProgram.run
      ((delta, target), values) =
      values.mapIdx fun index value =>
        (1 - delta) * value +
          (if index = target then delta else 0) := by
  simp [rationalNormalizedUnshiftProgram]

end SymPlGH.Complexity.Structured
