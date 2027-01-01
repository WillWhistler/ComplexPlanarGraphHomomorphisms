module

public import SymPlGH.Complexity.Structured.RationalNormalizedCoordinateInequalitiesProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedMassInequalitiesProgram
public import SymPlGH.Core.Rational.RationalNormalizedRelaxedInequalitySourceSize

/-!
# Typed readout of coordinate and mass inequalities

Column-marker frames pay for the negative identity and both unit-mass
rows, including the zero-column case.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

/-- The physical negative identity rows equal the named coordinate
inequalities at the supplied tolerance. -/
theorem rationalNormalizedCoordinateInequalitiesProgram_finite
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (epsilon : ℚ) :
    rationalNormalizedCoordinateInequalitiesProgram.run
        (List.replicate n (), epsilon) =
      List.ofFn fun j : Fin n =>
        (List.ofFn
            (normalizedInequalityCoefficients A b
              (.coordinate j)),
          (normalizedInequalityRHS A b (.coordinate j) : ℚ) +
            epsilon * normalizedInequalityScale A b
              (.coordinate j)) := by
  rw [rationalNormalizedCoordinateInequalitiesProgram_run]
  simp only [List.length_replicate]
  rw [List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [normalizedInequalityCoefficients,
    normalizedInequalityRHS, normalizedInequalityScale]
  simp only [Function.comp_def, Int.cast_zero, zero_add, mul_one]
  congr 1
  rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro k _
  simp [Fin.ext_iff, eq_comm]

/-- The physical mass rows equal the named upper and lower rows at the
supplied tolerance. -/
theorem rationalNormalizedMassInequalitiesProgram_finite
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (epsilon : ℚ) :
    rationalNormalizedMassInequalitiesProgram.run
        (List.replicate n (), epsilon) =
      [(List.ofFn
          (normalizedInequalityCoefficients A b .massUpper),
          (normalizedInequalityRHS A b .massUpper : ℚ) +
            epsilon * normalizedInequalityScale A b .massUpper),
       (List.ofFn
          (normalizedInequalityCoefficients A b .massLower),
          (normalizedInequalityRHS A b .massLower : ℚ) +
            epsilon * normalizedInequalityScale A b .massLower)] := by
  rw [rationalNormalizedMassInequalitiesProgram_run]
  simp [normalizedInequalityCoefficients,
    normalizedInequalityRHS, normalizedInequalityScale]

end SymPlGH.Bridge
