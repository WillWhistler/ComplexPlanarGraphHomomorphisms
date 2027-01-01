module

public import SymPlGH.Complexity.Structured.RationalNormalizedEqualityInequalitiesProgram
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.IntegerAddition
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Relaxed unit-mass inequalities

The physical variable-marker frames pay for the two all-one integer
rows. Their count is converted to a rational before computing the
row-scaled tolerance.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedMassInequalitiesProgram.Q := ratBitEncoding
open RationalNormalizedMassInequalitiesProgram
abbrev RationalNormalizedMassInequalitiesProgram.I := intBitEncoding
abbrev RationalNormalizedMassInequalitiesProgram.IL := listBitEncoding I
abbrev RationalNormalizedMassInequalitiesProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedMassInequalitiesProgram.Row := prodBitEncoding IL Q
abbrev RationalNormalizedMassInequalitiesProgram.Input := prodBitEncoding UL Q

/-- Print both unit-mass orientations at a rational tolerance. -/
noncomputable def rationalNormalizedMassInequalitiesProgram :
    Program (List Unit × ℚ) (List (List ℤ × ℚ))
      Input (listBitEncoding Row) := by
  let markers := projectFirst UL Q
  let epsilon := projectSecond UL Q
  let ones := (mapFramedList
    (constant unitBitEncoding I (1 : ℤ))).comp markers
  let negativeOnes := (mapFramedList integerNegation).comp ones
  let columnCount := naturalToRational.comp
    ((unaryToBinary.comp
      (framedListLengthUnary unitBitEncoding)).comp markers)
  let slack := rationalMultiplication.comp
    (epsilon.fanout columnCount)
  let upperRHS := rationalAddition.comp
    ((constant Input Q (1 : ℚ)).fanout slack)
  let lowerRHS := rationalAddition.comp
    ((constant Input Q (-1 : ℚ)).fanout slack)
  exact rationalNormalizedInequalityPairListProgram.comp
    ((ones.fanout upperRHS).fanout
      (negativeOnes.fanout lowerRHS))

/-- The program prints the two relaxed unit-mass inequalities `∑ xᵢ ≤ 1 + ε n` and `-∑ xᵢ ≤ -1 + ε
    n`. -/
@[simp] theorem rationalNormalizedMassInequalitiesProgram_run
    (markers : List Unit) (epsilon : ℚ) :
    rationalNormalizedMassInequalitiesProgram.run
        (markers, epsilon) =
      [(List.replicate markers.length (1 : ℤ),
          (1 : ℚ) + epsilon * markers.length),
       (List.replicate markers.length (-1 : ℤ),
          (-1 : ℚ) + epsilon * markers.length)] := by
  have hones :
      markers.map
          (constant unitBitEncoding I (1 : ℤ)).run =
        List.replicate markers.length (1 : ℤ) := by
    calc
      _ = markers.map (fun _ => (1 : ℤ)) := by
        apply List.map_congr_left
        intro marker _
        exact constant_run unitBitEncoding I 1 marker
      _ = _ := by simp
  have hnegative :
      (List.replicate markers.length (1 : ℤ)).map
          integerNegation.run =
        List.replicate markers.length (-1 : ℤ) := by
    simp [List.map_replicate]
  simp [rationalNormalizedMassInequalitiesProgram,
    hones, hnegative]

end SymPlGH.Complexity.Structured
