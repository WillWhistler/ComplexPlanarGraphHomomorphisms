module

public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleStepProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedFullInequalityInfinityCentralOracleFinite
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedStepFinite

/-!
# Typed adaptive oracle step

The physical one-step program distinguishes acceptance, an empty
half-gap region, and a nonzero central cut. In the cut case the
guarded update preserves the positive shape margin.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 8192

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

abbrev AdaptiveSource {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit) :=
  ((List.ofFn fun row : Fin m => List.ofFn (A row),
      List.ofFn b),
    ([], List.replicate n ()))

abbrev AdaptiveState {n : ℕ}
    (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (completed : List Unit) :=
  ((List.ofFn center,
      List.ofFn fun row : Fin n => List.ofFn (shape row)),
    completed)

/-- Acceptance of the adaptive step is equivalent to satisfaction of
all printed half-gap inequalities. In this case the state is retained. -/
theorem rationalEllipsoidAdaptiveOracleStepProgram_accept_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (completed : List Unit) :
    rationalEllipsoidAdaptiveOracleStepProgram.run
        (AdaptiveSource A b, AdaptiveState center shape completed) =
          (none, AdaptiveState center shape completed) ↔
      ∀ c : NormalizedInequality m n,
        (∑ j : Fin n,
          (normalizedInequalityCoefficients A b c j : ℚ) *
            center j) ≤
          normalizedInequalityHalfGapRHS A b c := by
  rw [rationalEllipsoidAdaptiveOracleStepProgram_run]
  rw [← rationalNormalizedFullInequalityInfinityCentralOracleProgram_none_iff
    A b center]
  cases h : rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
      (AdaptiveSource A b, List.ofFn center) with
  | none => simp
  | some inner =>
      cases inner <;> simp

/-- An inconsistent zero row terminates with the old state and
certifies that the real half-gap region is empty. -/
theorem rationalEllipsoidAdaptiveOracleStepProgram_zero_empty
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (completed : List Unit)
    (hzero :
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (AdaptiveSource A b, List.ofFn center) = some none) :
    rationalEllipsoidAdaptiveOracleStepProgram.run
        (AdaptiveSource A b, AdaptiveState center shape completed) =
          (some none, AdaptiveState center shape completed) ∧
      ∀ point : Fin n → ℝ,
        ¬ (∀ row ∈
          rationalNormalizedFullInequalitySourceProgram.run
            (AdaptiveSource A b),
          printedIntegerInequalityHoldsReal row point) := by
  constructor
  · simp [rationalEllipsoidAdaptiveOracleStepProgram_run, hzero]
  · exact rationalNormalizedFullInequalityInfinityCentralOracleProgram_zero_empty
      A b center hzero

/-- A central-cut outcome invokes the guarded update and extends its
iteration markers. Its normal is coordinatewise bounded by one and
attains absolute value one. -/
theorem rationalEllipsoidAdaptiveOracleStepProgram_cut
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (completed : List Unit) (cut : List ℚ × ℚ)
    (hcut :
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (AdaptiveSource A b, List.ofFn center) = some (some cut)) :
    rationalEllipsoidAdaptiveOracleStepProgram.run
        (AdaptiveSource A b, AdaptiveState center shape completed) =
      (some (some ()),
        (rationalEllipsoidGuardedStepProgram.run
          ((List.ofFn center,
            List.ofFn fun row : Fin n => List.ofFn (shape row)),
            (cut.1, completed)),
          completed ++ [()])) ∧
      ∃ coefficients : Fin n → ℚ,
        cut.1 = List.ofFn coefficients ∧
        cut.2 = ∑ j : Fin n, coefficients j * center j ∧
        (∀ j, |coefficients j| ≤ 1) ∧
        (∃ j, |coefficients j| = 1) ∧
        ∀ point : Fin n → ℝ,
          (∀ row ∈
            rationalNormalizedFullInequalitySourceProgram.run
              (AdaptiveSource A b),
            printedIntegerInequalityHoldsReal row point) →
          (∑ j : Fin n,
            ((cut.1[j.val]?.getD 0 : ℚ) : ℝ) * point j) ≤
              (cut.2 : ℝ) := by
  constructor
  · simp [rationalEllipsoidAdaptiveOracleStepProgram_run, hcut]
  · obtain ⟨coefficients, hnormal, hcenter, hbound, hunit⟩ :=
      rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_shape
        A b center cut hcut
    refine ⟨coefficients, hnormal, hcenter, hbound, hunit, ?_⟩
    intro point hpoint
    exact rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_validReal
      A b center point cut hcut hpoint

/-- The adaptive cut branch preserves the guarded positive-definite
shape and its explicit quadratic lower margin. -/
theorem rationalEllipsoidAdaptiveOracleStepProgram_cut_shape_invariant
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (completed : List Unit) (cut : List ℚ × ℚ)
    (hcut :
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (AdaptiveSource A b, List.ofFn center) = some (some cut))
    (hn : 2 ≤ n)
    (hshape : Matrix.PosDef
      (fun row column : Fin n => (shape row column : ℝ)))
    (hmargin : ∀ vector : Fin n → ℝ,
      (1 / (6 : ℝ) ^ completed.length) *
          (∑ index : Fin n, vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector)) :
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        (((((rationalEllipsoidAdaptiveOracleStepProgram.run
          (AdaptiveSource A b,
            AdaptiveState center shape completed)).2.1.2[row.val]!)[column.val]! : ℚ) : ℝ))
    printed.PosDef ∧
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ (completed.length + 1)) *
            (∑ index : Fin n, vector index ^ 2) ≤
          star vector ⬝ᵥ (printed *ᵥ vector) := by
  obtain ⟨coefficients, hcoeff, _, _, ⟨index, hunit⟩⟩ :=
    rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_shape
      A b center cut hcut
  have hnonzero : ∃ index : Fin n, coefficients index ≠ 0 := by
    refine ⟨index, ?_⟩
    intro hz
    simp [hz] at hunit
  have hguard := rationalEllipsoidGuardedStepProgram_shape_invariant
    center shape coefficients completed hn hshape hnonzero hmargin
  dsimp only
  simp only [rationalEllipsoidAdaptiveOracleStepProgram_run, hcut,
    Option.map_some]
  rw [hcoeff]
  simpa only using hguard

end SymPlGH.Bridge
