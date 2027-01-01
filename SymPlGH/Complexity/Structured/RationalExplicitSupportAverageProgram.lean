module

public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Source-paid equal-weight rational vector average

The base vector physically frames the output coordinates. For each
coordinate the machine extracts that column from the framed witness
vectors, sums it with the base value, and divides by one plus the
physical witness count. Missing witness coordinates contribute zero;
the exact finite theorem uses equal-width vectors.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalExplicitSupportAverageProgram.Q := ratBitEncoding
open RationalExplicitSupportAverageProgram
abbrev RationalExplicitSupportAverageProgram.QL := listBitEncoding Q
abbrev RationalExplicitSupportAverageProgram.QLL := listBitEncoding QL
abbrev RationalExplicitSupportAverageProgram.N := natBitEncoding
abbrev RationalExplicitSupportAverageProgram.Input := prodBitEncoding QL QLL
abbrev RationalExplicitSupportAverageProgram.Retained := prodBitEncoding QLL Q
abbrev RationalExplicitSupportAverageProgram.Indexed := prodBitEncoding N Q
abbrev RationalExplicitSupportAverageProgram.CellInput := prodBitEncoding Retained Indexed

/-- Average one base coordinate with the corresponding coordinates of
all physically supplied witness vectors. -/
noncomputable def rationalExplicitSupportAverageCellProgram :
    Program ((List (List ℚ) × ℚ) × (ℕ × ℚ)) ℚ
      CellInput Q := by
  let retained := projectFirst Retained Indexed
  let indexed := projectSecond Retained Indexed
  let witnesses := (projectFirst QLL Q).comp retained
  let denominator := (projectSecond QLL Q).comp retained
  let index := (projectFirst N Q).comp indexed
  let baseValue := (projectSecond N Q).comp indexed
  let column := rationalColumnProgram.comp
    (witnesses.fanout index)
  let total := rationalAddition.comp
    (baseValue.fanout (rationalListSum.comp column))
  exact rationalDivision.comp
    (total.fanout denominator)

/-- The cell program sums the base value and the witness column and divides by the denominator. -/
@[simp] theorem rationalExplicitSupportAverageCellProgram_run
    (witnesses : List (List ℚ)) (denominator : ℚ)
    (index : ℕ) (baseValue : ℚ) :
    rationalExplicitSupportAverageCellProgram.run
      ((witnesses, denominator), (index, baseValue)) =
      (baseValue +
        (rationalColumnProgram.run (witnesses, index)).sum) /
          denominator := by
  simp [rationalExplicitSupportAverageCellProgram]

/-- Equal-weight average of a physical base vector and one framed
list of witness vectors. -/
noncomputable def rationalExplicitSupportAverageProgram :
    Program (List ℚ × List (List ℚ)) (List ℚ)
      Input QL := by
  let base := projectFirst QL QLL
  let witnesses := projectSecond QL QLL
  let count := (lengthFramedList QL).comp witnesses
  let denominator := naturalToRational.comp
    (successor.comp count)
  let retained := witnesses.fanout denominator
  exact (indexedRetainedWordRow
    rationalExplicitSupportAverageCellProgram).comp
      (retained.fanout base)

/-- The program returns the equal-weight average of the base vector and the witness vectors. -/
@[simp] theorem rationalExplicitSupportAverageProgram_run
    (base : List ℚ) (witnesses : List (List ℚ)) :
    rationalExplicitSupportAverageProgram.run
      (base, witnesses) =
      base.mapIdx fun index value =>
        (value +
          (rationalColumnProgram.run (witnesses, index)).sum) /
            ((witnesses.length + 1 : ℕ) : ℚ) := by
  simp [rationalExplicitSupportAverageProgram]

end SymPlGH.Complexity.Structured
