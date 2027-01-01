module

public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityOracleProgram
public import SymPlGH.Bridge.Rational.RationalPrintedInequalityOracleFinite
public import SymPlGH.Bridge.Rational.RationalNormalizedFullInequalityReal
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import Mathlib.Tactic

/-!
# Typed exact oracle for the normalized half-gap polytope

On a finite rational equality system, the source-paid program accepts
exactly the rational candidates satisfying every named half-gap
inequality. A returned row is a printed source row that strictly
rejects the supplied candidate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

/-- The dot product of the printed half-gap row with `y` is the sum of the normalised inequality
    coefficients times `y`. -/
theorem normalizedHalfGapPrintedRow_dot
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : NormalizedInequality m n)
    (y : Fin n → ℚ) :
    rationalDotProductProgram.run
        ((normalizedHalfGapPrintedRow A b c).1.map
            (fun value : ℤ => (value : ℚ)),
          List.ofFn y) =
      ∑ j : Fin n,
        (normalizedInequalityCoefficients A b c j : ℚ) * y j := by
  change rationalDotProductProgram.run
      ((List.ofFn
          (normalizedInequalityCoefficients A b c)).map
            (fun value : ℤ => (value : ℚ)),
        List.ofFn y) = _
  rw [List.map_ofFn]
  exact rationalDotProductProgram_finite
    (fun j =>
      (normalizedInequalityCoefficients A b c j : ℚ)) y

/-- The source-paid candidate oracle returns `none` exactly for a
rational point satisfying every named half-gap inequality. -/
theorem rationalNormalizedFullInequalityOracleProgram_none_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ) :
    rationalNormalizedFullInequalityOracleProgram.run
        (((List.ofFn fun row : Fin m => List.ofFn (A row),
            List.ofFn b),
          ([], List.replicate n ())),
          List.ofFn y) = none ↔
      ∀ c : NormalizedInequality m n,
        (∑ j : Fin n,
          (normalizedInequalityCoefficients A b c j : ℚ) *
            y j) ≤
          normalizedInequalityHalfGapRHS A b c := by
  rw [rationalNormalizedFullInequalityOracleProgram_run,
    rationalPrintedInequalityOracleProgram_none_iff,
    rationalNormalizedFullInequalitySourceProgram_eq_namedRows]
  constructor
  · intro h c
    have hmem :
        normalizedHalfGapPrintedRow A b c ∈
          (normalizedHalfGapIndexOrder m n).map
            (normalizedHalfGapPrintedRow A b) :=
      List.mem_map.mpr
        ⟨c, normalizedHalfGapIndexOrder_complete c, rfl⟩
    have hrow := h _ hmem
    rw [normalizedHalfGapPrintedRow_dot] at hrow
    exact hrow
  · intro h row hmem
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
    rw [normalizedHalfGapPrintedRow_dot]
    exact h c

/-- For a rational candidate, oracle acceptance is precisely
membership of its real cast in the printed half-gap region. -/
theorem rationalNormalizedFullInequalityOracleProgram_none_iff_real
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ) :
    rationalNormalizedFullInequalityOracleProgram.run
        (((List.ofFn fun row : Fin m => List.ofFn (A row),
            List.ofFn b),
          ([], List.replicate n ())),
          List.ofFn y) = none ↔
      ∀ row ∈
        rationalNormalizedFullInequalitySourceProgram.run
          ((List.ofFn fun r : Fin m => List.ofFn (A r),
            List.ofFn b),
            ([], List.replicate n ())),
        printedIntegerInequalityHoldsReal row
          (fun j => (y j : ℝ)) := by
  rw [rationalNormalizedFullInequalityOracleProgram_none_iff,
    rationalNormalizedFullInequalitySourceProgram_real_iff]
  apply forall_congr'
  intro c
  constructor <;> intro h <;> exact_mod_cast h

/-- Any row returned by the source-paid oracle belongs to the complete
physical half-gap source and is violated by the rational candidate. -/
theorem rationalNormalizedFullInequalityOracleProgram_some
    (source : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
    (vector : List ℚ) (row : List ℤ × ℚ)
    (h : rationalNormalizedFullInequalityOracleProgram.run
        (source, vector) = some row) :
    row ∈ rationalNormalizedFullInequalitySourceProgram.run source ∧
      row.2 < rationalDotProductProgram.run
        (row.1.map fun value : ℤ => (value : ℚ), vector) := by
  rw [rationalNormalizedFullInequalityOracleProgram_run] at h
  exact rationalPrintedInequalityOracleProgram_some
    _ _ _ h

end SymPlGH.Bridge
