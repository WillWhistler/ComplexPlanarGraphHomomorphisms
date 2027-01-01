module

public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityInfinityCentralOracleProgram
public import SymPlGH.Bridge.Rational.RationalPrintedInequalityInfinityFinite
public import SymPlGH.Bridge.Rational.RationalNormalizedFullInequalityOracleFinite
public import SymPlGH.Bridge.Rational.RationalCenteredCutFinite
public import Mathlib.Tactic

/-!
# Typed three-outcome half-gap ellipsoid oracle

The source-paid oracle reports exact acceptance, a violated zero row
that makes the real half-gap region empty, or a central cut with a
unit-infinity normal valid on the entire real half-gap region.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 8192

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

abbrev TypedSource {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit) :=
  ((List.ofFn fun row : Fin m => List.ofFn (A row),
      List.ofFn b),
    ([], List.replicate n ()))

/-- The outer absent constructor means the rational candidate passes
every printed half-gap inequality. -/
theorem rationalNormalizedFullInequalityInfinityCentralOracleProgram_none_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ) :
    rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (TypedSource A b, List.ofFn y) = none ↔
      ∀ c : NormalizedInequality m n,
        (∑ j : Fin n,
          (normalizedInequalityCoefficients A b c j : ℚ) *
            y j) ≤
          normalizedInequalityHalfGapRHS A b c := by
  rw [rationalNormalizedFullInequalityInfinityCentralOracleProgram_run]
  simp only [Option.map_eq_none_iff]
  exact rationalNormalizedFullInequalityOracleProgram_none_iff
    A b y

private theorem infinityCentral_some_factor
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ)
    (outcome : Option (List ℚ × ℚ))
    (h :
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (TypedSource A b, List.ofFn y) = some outcome) :
    ∃ c : NormalizedInequality m n,
      outcome =
        (rationalPrintedInequalityInfinityProgram.run
          (normalizedHalfGapPrintedRow A b c)).map
            (fun normalized =>
              rationalCenteredCutProgram.run
                (normalized, List.ofFn y)) ∧
      normalizedInequalityHalfGapRHS A b c <
        ∑ j : Fin n,
          (normalizedInequalityCoefficients A b c j : ℚ) *
            y j := by
  rw [rationalNormalizedFullInequalityInfinityCentralOracleProgram_run]
    at h
  cases hraw :
      rationalNormalizedFullInequalityOracleProgram.run
        (TypedSource A b, List.ofFn y) with
  | none => simp [hraw] at h
  | some row =>
      have houtcome :
          outcome =
            (rationalPrintedInequalityInfinityProgram.run row).map
              (fun normalized =>
                rationalCenteredCutProgram.run
                  (normalized, List.ofFn y)) := by
        simpa only [hraw, Option.map_some,
          Option.some.injEq] using h.symm
      obtain ⟨hsource, hstrict⟩ :=
        rationalNormalizedFullInequalityOracleProgram_some
          (TypedSource A b) (List.ofFn y) row hraw
      rw [rationalNormalizedFullInequalitySourceProgram_eq_namedRows]
        at hsource
      obtain ⟨c, _, hrow⟩ := List.mem_map.mp hsource
      subst row
      refine ⟨c, houtcome, ?_⟩
      rw [normalizedHalfGapPrintedRow_dot] at hstrict
      exact hstrict

/-- A returned zero row proves the printed real half-gap region is
empty. This outcome also covers the zero-variable input. -/
theorem rationalNormalizedFullInequalityInfinityCentralOracleProgram_zero_empty
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ)
    (hzero :
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (TypedSource A b, List.ofFn y) = some none) :
    ∀ point : Fin n → ℝ,
      ¬ (∀ row ∈
        rationalNormalizedFullInequalitySourceProgram.run
          (TypedSource A b),
        printedIntegerInequalityHoldsReal row point) := by
  obtain ⟨c, hrow, hstrict⟩ :=
    infinityCentral_some_factor A b y none hzero
  have hnormal :
      rationalPrintedInequalityInfinityProgram.run
        (normalizedHalfGapPrintedRow A b c) = none := by
    simpa using hrow.symm
  have hscale :
      infinityScale
        (normalizedInequalityCoefficients A b c) = 0 :=
    (rationalPrintedInequalityInfinityProgram_none_iff
      (normalizedInequalityCoefficients A b c)
      (normalizedInequalityHalfGapRHS A b c)).mp
        hnormal
  intro point hpoint
  have hrowPoint :=
    (rationalNormalizedFullInequalitySourceProgram_real_iff
      A b point).mp hpoint c
  exact
    (rationalPrintedInequality_zero_rejection_empty
      (normalizedInequalityCoefficients A b c)
      (normalizedInequalityHalfGapRHS A b c)
      y hscale hstrict point) hrowPoint

private theorem infinityCentral_cut_factor
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ)
    (cut : List ℚ × ℚ)
    (hcut :
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (TypedSource A b, List.ofFn y) = some (some cut)) :
    ∃ c : NormalizedInequality m n,
      0 < infinityScale
        (normalizedInequalityCoefficients A b c) ∧
      cut = rationalCenteredCutProgram.run
        ((List.ofFn fun j : Fin n =>
            (normalizedInequalityCoefficients A b c j : ℚ) /
              infinityScale
                (normalizedInequalityCoefficients A b c),
          normalizedInequalityHalfGapRHS A b c /
            infinityScale
              (normalizedInequalityCoefficients A b c)),
          List.ofFn y) ∧
      normalizedInequalityHalfGapRHS A b c <
        ∑ j : Fin n,
          (normalizedInequalityCoefficients A b c j : ℚ) *
            y j := by
  obtain ⟨c, hrow, hstrict⟩ :=
    infinityCentral_some_factor A b y (some cut) hcut
  cases hnormal :
      rationalPrintedInequalityInfinityProgram.run
        (normalizedHalfGapPrintedRow A b c) with
  | none => simp [hnormal] at hrow
  | some normalized =>
      change rationalPrintedInequalityInfinityProgram.run
        (List.ofFn (normalizedInequalityCoefficients A b c),
          normalizedInequalityHalfGapRHS A b c) =
            some normalized at hnormal
      have hscale :
          0 < infinityScale
            (normalizedInequalityCoefficients A b c) := by
        have hne :
            infinityScale
              (normalizedInequalityCoefficients A b c) ≠ 0 := by
          intro hz
          have habsent :=
            rationalPrintedInequalityInfinityProgram_zero
              (normalizedInequalityCoefficients A b c)
              (normalizedInequalityHalfGapRHS A b c)
              hz
          rw [hnormal] at habsent
          contradiction
        have hnonneg :=
          rationalPrintedInequalityInfinityScale_nonneg
            (normalizedInequalityCoefficients A b c)
        exact lt_of_le_of_ne hnonneg (Ne.symm hne)
      have hnormalized :
          normalized =
            (List.ofFn (fun j : Fin n =>
              (normalizedInequalityCoefficients A b c j : ℚ) /
                infinityScale
                  (normalizedInequalityCoefficients A b c)),
              normalizedInequalityHalfGapRHS A b c /
                infinityScale
                  (normalizedInequalityCoefficients A b c)) := by
        have hfinite :=
          rationalPrintedInequalityInfinityProgram_finite
            (normalizedInequalityCoefficients A b c)
            (normalizedInequalityHalfGapRHS A b c)
            hscale
        rw [hnormal] at hfinite
        exact Option.some.inj hfinite
      refine ⟨c, hscale, ?_, hstrict⟩
      change some cut =
        (rationalPrintedInequalityInfinityProgram.run
          (List.ofFn (normalizedInequalityCoefficients A b c),
            normalizedInequalityHalfGapRHS A b c)).map
              (fun value =>
                rationalCenteredCutProgram.run
                  (value, List.ofFn y)) at hrow
      rw [hnormal] at hrow
      simpa only [Option.map_some, Option.some.injEq,
        hnormalized] using hrow

/-- A returned cut has exactly the queried rational center as its
bound, and its normal has infinity norm one. -/
theorem rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_shape
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ)
    (cut : List ℚ × ℚ)
    (hcut :
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (TypedSource A b, List.ofFn y) = some (some cut)) :
    ∃ coefficients : Fin n → ℚ,
      cut.1 = List.ofFn coefficients ∧
      cut.2 = ∑ j : Fin n,
        coefficients j * y j ∧
      (∀ j, |coefficients j| ≤ 1) ∧
      (∃ j, |coefficients j| = 1) := by
  obtain ⟨c, hscale, hrow, _⟩ :=
    infinityCentral_cut_factor A b y cut hcut
  let coefficients : Fin n → ℚ := fun j =>
    (normalizedInequalityCoefficients A b c j : ℚ) /
      infinityScale
        (normalizedInequalityCoefficients A b c)
  have hshape :=
    rationalPrintedInequalityInfinity_unit
      (normalizedInequalityCoefficients A b c) hscale
  rw [hrow, rationalCenteredCutProgram_finite]
  exact ⟨coefficients, rfl, rfl, hshape.1, hshape.2⟩

/-- Every real point in the printed half-gap region satisfies a
returned unit-infinity central cut. -/
theorem rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_validReal
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ)
    (point : Fin n → ℝ) (cut : List ℚ × ℚ)
    (hcut :
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (TypedSource A b, List.ofFn y) = some (some cut))
    (hpoint :
      ∀ row ∈
        rationalNormalizedFullInequalitySourceProgram.run
          (TypedSource A b),
        printedIntegerInequalityHoldsReal row point) :
    (∑ j : Fin n,
      ((cut.1[j.val]?.getD 0 : ℚ) : ℝ) * point j) ≤
        (cut.2 : ℝ) := by
  obtain ⟨c, hscale, hrow, hstrict⟩ :=
    infinityCentral_cut_factor A b y cut hcut
  let coefficients : Fin n → ℚ := fun j =>
    (normalizedInequalityCoefficients A b c j : ℚ) /
      infinityScale
        (normalizedInequalityCoefficients A b c)
  let rhs : ℚ :=
    normalizedInequalityHalfGapRHS A b c /
      infinityScale
        (normalizedInequalityCoefficients A b c)
  have hrawReal :=
    (rationalNormalizedFullInequalitySourceProgram_real_iff
      A b point).mp hpoint c
  have hnormalReal :
      (∑ j : Fin n,
        (coefficients j : ℝ) * point j) ≤ (rhs : ℝ) := by
    exact
      (rationalPrintedInequalityInfinity_real_iff
        (normalizedInequalityCoefficients A b c)
        (normalizedInequalityHalfGapRHS A b c)
        point hscale).2 hrawReal
  have hnormalStrict :
      rhs < ∑ j : Fin n,
        coefficients j * y j := by
    have hnot :
        ¬ (∑ j : Fin n,
          coefficients j * y j) ≤ rhs := by
      intro hle
      have hraw :=
        (rationalPrintedInequalityInfinity_iff
          (normalizedInequalityCoefficients A b c)
          (normalizedInequalityHalfGapRHS A b c)
          y hscale).mp hle
      exact (not_le.mpr hstrict) hraw
    exact lt_of_not_ge hnot
  rw [hrow]
  exact rationalCenteredCutProgram_validReal
    coefficients rhs y point hnormalReal hnormalStrict

/-- The central cut satisfies the weak-separation inequality at any
nonnegative rational error allowance. Its normal has unit infinity
norm in the coordinatewise sense used by the rounded ellipsoid step. -/
theorem rationalNormalizedFullInequalityInfinityCentralOracleProgram_weakSeparation
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (y : Fin n → ℚ)
    (delta : ℚ) (hdelta : 0 ≤ delta)
    (cut : List ℚ × ℚ)
    (hcut :
      rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (TypedSource A b, List.ofFn y) = some (some cut)) :
    ∃ coefficients : Fin n → ℚ,
      cut.1 = List.ofFn coefficients ∧
      (∀ j, |coefficients j| ≤ 1) ∧
      (∃ j, |coefficients j| = 1) ∧
      ∀ point : Fin n → ℝ,
        (∀ row ∈
          rationalNormalizedFullInequalitySourceProgram.run
            (TypedSource A b),
          printedIntegerInequalityHoldsReal row point) →
        (∑ j : Fin n,
          (coefficients j : ℝ) * point j) ≤
          ((∑ j : Fin n,
            coefficients j * y j : ℚ) : ℝ) +
            (delta : ℝ) := by
  obtain ⟨coefficients, hcoeff, hcenter,
    hbound, hattained⟩ :=
    rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_shape
      A b y cut hcut
  refine ⟨coefficients, hcoeff, hbound,
    hattained, ?_⟩
  intro point hpoint
  have hvalid :=
    rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_validReal
      A b y point cut hcut hpoint
  rw [hcoeff, hcenter] at hvalid
  have hdeltaReal : (0 : ℝ) ≤ (delta : ℝ) := by
    exact_mod_cast hdelta
  simpa using hvalid.trans
    (le_add_of_nonneg_right hdeltaReal)

/-- A zero-variable source cannot return a unit-infinity cut; it
reports exact acceptance or an inconsistent zero row. -/
theorem rationalNormalizedFullInequalityInfinityCentralOracleProgram_zeroDimension_noCut
    {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℚ)
    (b : Fin m → ℚ) (y : Fin 0 → ℚ)
    (cut : List ℚ × ℚ) :
    ¬ rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
      (TypedSource A b, List.ofFn y) = some (some cut) := by
  intro hcut
  obtain ⟨_, _, _, _, ⟨j, _⟩⟩ :=
    rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_shape
      A b y cut hcut
  exact Fin.elim0 j

end SymPlGH.Bridge
