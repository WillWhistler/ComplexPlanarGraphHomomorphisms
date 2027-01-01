module

public import SymPlGH.Complexity.Structured.RationalAugmentedRowsProgram
public import SymPlGH.Complexity.Structured.RationalSourceGapProgram
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Normalized rational source from precomputed equality rows

The extra equality rows may come from a cocycle basis, a computed
kernel projection, or another costed printer. This standard-TM2
program appends those rows, their zero right-hand sides, and the
explicit mass-one row. It also prints the augmented source and its
source-relative support threshold.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedJoinedSourceProgram.Q := ratBitEncoding
open RationalNormalizedJoinedSourceProgram
abbrev RationalNormalizedJoinedSourceProgram.QL := listBitEncoding Q
abbrev RationalNormalizedJoinedSourceProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedJoinedSourceProgram.U := unitBitEncoding
abbrev RationalNormalizedJoinedSourceProgram.UL := listBitEncoding U
abbrev RationalNormalizedJoinedSourceProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedJoinedSourceProgram.Extra := prodBitEncoding QLL UL
abbrev RationalNormalizedJoinedSourceProgram.Input := prodBitEncoding Basic Extra
abbrev RationalNormalizedJoinedSourceProgram.Output := prodBitEncoding QLL QL

/-- Append printed extra equality rows and an explicit mass-one row
to a supplied rational equality system. -/
noncomputable def rationalNormalizedJoinedSourceProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
      (List (List ℚ) × List ℚ) Input Output := by
  let basic := projectFirst Basic Extra
  let extra := projectSecond Basic Extra
  let baseRows := (projectFirst QLL QL).comp basic
  let baseRHS := (projectSecond QLL QL).comp basic
  let extraRows := (projectFirst QLL UL).comp extra
  let markers := (projectSecond QLL UL).comp extra
  let joinedRows := (appendFramedList QL).comp
    (baseRows.fanout extraRows)
  let ones := (mapFramedList (constant U Q 1)).comp markers
  let allRows := (appendSingletonFramedList QL).comp
    (joinedRows.fanout ones)
  let zeros := (mapFramedList (constant QL Q 0)).comp extraRows
  let joinedRHS := (appendFramedList Q).comp
    (baseRHS.fanout zeros)
  let one := constant Input Q 1
  let allRHS := (appendSingletonFramedList Q).comp
    (joinedRHS.fanout one)
  exact allRows.fanout allRHS

/-- The program appends the extra rows with zero right-hand side and the unit-mass row to the base
    system. -/
@[simp] theorem rationalNormalizedJoinedSourceProgram_run
    (baseRows : List (List ℚ)) (baseRHS : List ℚ)
    (extraRows : List (List ℚ))
    (markers : List Unit) :
    rationalNormalizedJoinedSourceProgram.run
        ((baseRows, baseRHS), (extraRows, markers)) =
      (baseRows ++ extraRows ++
          [List.replicate markers.length (1 : ℚ)],
        baseRHS ++ List.replicate extraRows.length (0 : ℚ) ++
          [1]) := by
  simp [rationalNormalizedJoinedSourceProgram]
  constructor
  · induction markers with
    | nil => rfl
    | cons marker rest ih =>
        simp [constant_run, ih, List.replicate_succ]
  · induction extraRows with
    | nil => rfl
    | cons row rest ih =>
        simp [constant_run, ih, List.replicate_succ]

/-- Print the normalized equality packet in augmented-row form. -/
noncomputable def rationalNormalizedJoinedAugmentedSourceProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
      (List (List ℚ)) Input QLL :=
  rationalAugmentedRowsProgram.comp
    rationalNormalizedJoinedSourceProgram

/-- The program prints the augmented matrix of the joined source. -/
@[simp] theorem rationalNormalizedJoinedAugmentedSourceProgram_run
    (baseRows : List (List ℚ)) (baseRHS : List ℚ)
    (extraRows : List (List ℚ))
    (markers : List Unit) :
    rationalNormalizedJoinedAugmentedSourceProgram.run
        ((baseRows, baseRHS), (extraRows, markers)) =
      rationalAugmentedRowsProgram.run
        (rationalNormalizedJoinedSourceProgram.run
          ((baseRows, baseRHS), (extraRows, markers))) := rfl

/-- Compute the source-relative support threshold for the complete
normalized packet. -/
noncomputable def rationalNormalizedJoinedGapProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
      ℚ Input Q :=
  rationalSourceGapProgram.comp
    rationalNormalizedJoinedAugmentedSourceProgram

/-- The program computes the source gap of the joined augmented source. -/
@[simp] theorem rationalNormalizedJoinedGapProgram_run
    (baseRows : List (List ℚ)) (baseRHS : List ℚ)
    (extraRows : List (List ℚ))
    (markers : List Unit) :
    rationalNormalizedJoinedGapProgram.run
        ((baseRows, baseRHS), (extraRows, markers)) =
      rationalSourceGapProgram.run
        (rationalNormalizedJoinedAugmentedSourceProgram.run
          ((baseRows, baseRHS), (extraRows, markers))) := rfl

end SymPlGH.Complexity.Structured
