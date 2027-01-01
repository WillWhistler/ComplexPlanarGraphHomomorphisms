module

public import SymPlGH.Complexity.Structured.RationalNormalizedClearedRowInequalitiesProgram
public import SymPlGH.Complexity.Structured.RationalRowClearedCoefficientProgram
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Relaxed inequalities from every physical equality row

A complete framed rational equality-row list pays for denominator
clearing and both oriented integer inequalities at a shared rational
tolerance. The output is a flat framed list in source-row order.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedEqualityInequalitiesProgram.Q := ratBitEncoding
open RationalNormalizedEqualityInequalitiesProgram
abbrev RationalNormalizedEqualityInequalitiesProgram.QL := listBitEncoding Q
abbrev RationalNormalizedEqualityInequalitiesProgram.I := intBitEncoding
abbrev RationalNormalizedEqualityInequalitiesProgram.IL := listBitEncoding I
abbrev RationalRow := prodBitEncoding QL Q
abbrev RationalNormalizedEqualityInequalitiesProgram.RationalRows := listBitEncoding RationalRow
abbrev ClearedRow := prodBitEncoding IL I
abbrev RationalNormalizedEqualityInequalitiesProgram.InequalityRow := prodBitEncoding IL Q
abbrev InequalityRows := listBitEncoding InequalityRow
abbrev RationalNormalizedEqualityInequalitiesProgram.Input := prodBitEncoding RationalRows Q

/-- Turn a pair of printed inequality rows into a framed two-element list. -/
noncomputable def rationalNormalizedInequalityPairListProgram :
    Program ((List ℤ × ℚ) × (List ℤ × ℚ))
      (List (List ℤ × ℚ))
      (prodBitEncoding InequalityRow InequalityRow)
      InequalityRows := by
  let first := (singletonFramedList InequalityRow).comp
    (projectFirst InequalityRow InequalityRow)
  let second := (singletonFramedList InequalityRow).comp
    (projectSecond InequalityRow InequalityRow)
  exact (appendFramedList InequalityRow).comp
    (first.fanout second)

/-- The program lists the two inequalities in order. -/
@[simp] theorem rationalNormalizedInequalityPairListProgram_run
    (upper lower : List ℤ × ℚ) :
    rationalNormalizedInequalityPairListProgram.run
        (upper, lower) = [upper, lower] := by
  simp [rationalNormalizedInequalityPairListProgram]

/-- Print both oriented relaxed inequalities from every supplied
cleared equality row. -/
noncomputable def rationalNormalizedClearedRowsInequalitiesProgram :
    Program (List (List ℤ × ℤ) × ℚ)
      (List (List ℤ × ℚ))
      (prodBitEncoding (listBitEncoding ClearedRow) Q)
      InequalityRows := by
  let attached :=
    attachRetainedToFramedList ClearedRow Q
  let rows := (mapFramedList
    (rationalNormalizedInequalityPairListProgram.comp
      rationalNormalizedClearedRowInequalitiesProgram)).comp
        attached
  exact (flattenFramedList InequalityRow).comp rows

/-- The program prints both relaxed inequalities for every cleared equality row. -/
@[simp] theorem rationalNormalizedClearedRowsInequalitiesProgram_run
    (rows : List (List ℤ × ℤ)) (epsilon : ℚ) :
    rationalNormalizedClearedRowsInequalitiesProgram.run
        (rows, epsilon) =
      (rows.map fun row =>
        let pair :=
          rationalNormalizedClearedRowInequalitiesProgram.run
            (row, epsilon)
        [pair.1, pair.2]).flatten := by
  simp [rationalNormalizedClearedRowsInequalitiesProgram,
    rationalNormalizedInequalityPairListProgram,
    Function.comp_def]

/-- Clear every physical rational equality row and print its two
relaxed orientations. -/
noncomputable def rationalNormalizedEqualityInequalitiesProgram :
    Program (List (List ℚ × ℚ) × ℚ)
      (List (List ℤ × ℚ)) Input InequalityRows := by
  let rows := projectFirst RationalRows Q
  let epsilon := projectSecond RationalRows Q
  let cleared := rationalMatrixClearingProgram.comp rows
  exact rationalNormalizedClearedRowsInequalitiesProgram.comp
    (cleared.fanout epsilon)

/-- The program clears denominators in every equality row and prints both relaxed inequalities for
    each. -/
@[simp] theorem rationalNormalizedEqualityInequalitiesProgram_run
    (rows : List (List ℚ × ℚ)) (epsilon : ℚ) :
    rationalNormalizedEqualityInequalitiesProgram.run
        (rows, epsilon) =
      rationalNormalizedClearedRowsInequalitiesProgram.run
        (rationalMatrixClearingProgram.run rows, epsilon) := rfl

end SymPlGH.Complexity.Structured
