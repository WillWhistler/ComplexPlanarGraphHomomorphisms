module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57AdjacentResources
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55RotatePaired

/-!
# Cyclic selection of the adjacent nonzero pair

A clockwise rotation interchanges the two positive pair products
in the normalized four-port matchgate identity. It also preserves
even support and the vacuum. Any of the four adjacent pairs can
therefore be selected for the physical classification.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (binaryWordOfSupport binaryOneCount_wordOfSupport)

private theorem caiFuFourRotateOne_assignment
    {K : Type} [Field K] {palette : Palette K 2}
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (word : Fin 4 → Fin 2) :
    (caiFuFourRotateOne source).sourceValue word = source.sourceValue (rotateAssignmentN 1 word) := by
  have assignment : ∀ bits : Fin 4 → Fin 2,
      rotateAssignmentN 1 bits = ![bits 1,bits 2,bits 3,bits 0] := by decide
  rw [caiFuFourRotateOne_value, caiFuFourRotateOneTable, assignment]

/-- One clockwise turn preserves the vacuum, parity and the
nonmatchgate determinant defect of a normalized four-port source. -/
theorem caiFuFourRotateOne_preserves_normalized_nonmatchgate
    {K : Type} [Field K] [CharZero K] {palette : Palette K 2}
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    let rotated := caiFuFourRotateOne source
    CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients rotated) ∧
      rotated.sourceValue ![0,0,0,0] = 1 ∧
      ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients rotated) := by
  dsimp only
  have evenBits := CaiFuCoefficientEvenParity.actual_even_bits source even
  have rotatedEven : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients (caiFuFourRotateOne source)) := by
    intro support odd
    change (caiFuFourRotateOne source).sourceValue (binaryWordOfSupport support) = 0
    rw [caiFuFourRotateOne_assignment]
    apply evenBits
    rw [booleanHammingWeight_rotateAssignmentN, caiFuHammingWeight_eq_binaryOneCount,
      binaryOneCount_wordOfSupport]
    exact Nat.odd_iff.mp odd
  have atVacuum : (caiFuFourRotateOne source).sourceValue ![0,0,0,0] = 1 := by
    simpa [caiFuFourRotateOneTable] using vacuum
  refine ⟨rotatedEven, atVacuum, fun inside => outside ?_⟩
  have rotatedEquality :=
    (caiFuActualEvenFour_matchgate_iff_determinants (caiFuFourRotateOne source) rotatedEven atVacuum).mp inside
  apply (caiFuActualEvenFour_matchgate_iff_determinants source even vacuum).mpr
  simp only [caiFuFourRotateOne_value, caiFuFourRotateOneTable] at rotatedEquality
  change source.sourceValue ![1,1,1,1] -
      source.sourceValue ![0,1,1,0] * source.sourceValue ![1,0,0,1] =
    source.sourceValue ![1,1,0,0] * source.sourceValue ![0,0,1,1] -
      source.sourceValue ![1,0,1,0] * source.sourceValue ![0,1,0,1] at rotatedEquality
  linear_combination rotatedEquality

/-- A nonzero adjacent coefficient in any cyclic position gives one
of the physical alternatives of Theorem 5.7. -/
theorem caiFuTheorem57Resources_of_any_adjacent
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (adjacent :
      source.sourceValue ![0,0,1,1] ≠ 0 ∨ source.sourceValue ![0,1,1,0] ≠ 0 ∨
      source.sourceValue ![1,1,0,0] ≠ 0 ∨ source.sourceValue ![1,0,0,1] ≠ 0) :
    CaiFuTheorem57Resources P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have finish
      (row : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
      (rowEven : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients row))
      (rowVacuum : row.sourceValue ![0,0,0,0] = 1)
      (rowOutside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients row))
      (chosen : row.sourceValue ![0,0,1,1] ≠ 0) : CaiFuTheorem57Resources P := by
    rcases caiFuTheorem57Pairs_signs_or_resources P pin binary ternary row rowEven rowVacuum with signs | alternative
    · exact caiFuTheorem57Resources_of_adjacent P pin binary ternary row rowEven rowVacuum rowOutside signs chosen
    · exact alternative
  rcases adjacent with present | present | present | present
  · exact finish source even vacuum outside present
  · obtain ⟨hEven, hVacuum, hOutside⟩ :=
      caiFuFourRotateOne_preserves_normalized_nonmatchgate source even vacuum outside
    exact finish _ hEven hVacuum hOutside (by simpa [caiFuFourRotateOneTable] using present)
  · obtain ⟨hEven, hVacuum, hOutside⟩ :=
      caiFuFourRotateOne_preserves_normalized_nonmatchgate source even vacuum outside
    obtain ⟨hhEven, hhVacuum, hhOutside⟩ :=
      caiFuFourRotateOne_preserves_normalized_nonmatchgate _ hEven hVacuum hOutside
    exact finish _ hhEven hhVacuum hhOutside (by simpa [caiFuFourRotateOneTable] using present)
  · obtain ⟨hEven, hVacuum, hOutside⟩ :=
      caiFuFourRotateOne_preserves_normalized_nonmatchgate source even vacuum outside
    obtain ⟨hhEven, hhVacuum, hhOutside⟩ :=
      caiFuFourRotateOne_preserves_normalized_nonmatchgate _ hEven hVacuum hOutside
    obtain ⟨hhhEven, hhhVacuum, hhhOutside⟩ :=
      caiFuFourRotateOne_preserves_normalized_nonmatchgate _ hhEven hhVacuum hhOutside
    exact finish _ hhhEven hhhVacuum hhhOutside (by simpa [caiFuFourRotateOneTable] using present)

end SymPlGH.Bridge
