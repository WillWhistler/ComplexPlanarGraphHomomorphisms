module

public import SymPlGH.Core.Rational.RationalNormalizedInputGapSize
public import SymPlGH.Core.NormalizedEqualityRelaxationRealGeometry
public import Mathlib.Topology.Order.Real

/-!
# Rational and real points of the normalized relaxation

A real relaxed point can be approximated coordinatewise by a rational
point at a slightly larger tolerance. This allows the rational phase-I
infeasibility gap to control the real region used by a volume argument.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

private theorem rational_mulVec_cast
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (x : Fin n → ℚ) (row : Fin m) :
    (((A *ᵥ x) row : ℚ) : ℝ) =
      (A.map (Rat.castHom ℝ) *ᵥ
        (fun j => (x j : ℝ))) row := by
  simpa [Rat.castHom, Function.comp_def] using
    (RingHom.map_mulVec (Rat.castHom ℝ) A x row)

/-- A rational point satisfies the rational relaxed inequalities
exactly when its real cast satisfies the real ones. -/
theorem rationalNormalizedRelaxed_cast_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε : ℚ) (x : Fin n → ℚ) :
    normalizedEqualityRelaxed
      (A.map (Rat.castHom ℝ))
      (fun row => (b row : ℝ))
      (ε : ℝ) (fun j => (x j : ℝ)) ↔
    normalizedEqualityRelaxed A b ε x := by
  constructor
  · rintro ⟨hcoord, hrows, hmass⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h : ((-ε : ℚ) : ℝ) ≤ (x j : ℝ) := by
        simpa only [Rat.cast_neg] using hcoord j
      exact_mod_cast h
    · intro row
      have h := hrows row
      rw [← rational_mulVec_cast A x row] at h
      have hrat :
          (((|(A *ᵥ x) row - b row| : ℚ) : ℝ) ≤
            ((ε * ∑ j : Fin n, |A row j| : ℚ) : ℝ)) := by
        simpa [Matrix.map_apply, Rat.castHom] using h
      exact_mod_cast hrat
    · have hrat :
          (((|(∑ j : Fin n, x j) - 1| : ℚ) : ℝ) ≤
            (((n : ℚ) * ε : ℚ) : ℝ)) := by
        simpa only [Rat.cast_mul, Rat.cast_sum,
          Rat.cast_abs, Rat.cast_sub, Rat.cast_one,
          Rat.cast_natCast] using hmass
      exact_mod_cast hrat
  · rintro ⟨hcoord, hrows, hmass⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h : ((-ε : ℚ) : ℝ) ≤ (x j : ℝ) := by
        exact_mod_cast hcoord j
      simpa only [Rat.cast_neg] using h
    · intro row
      have h := hrows row
      have hreal :
          (((|(A *ᵥ x) row - b row| : ℚ) : ℝ) ≤
            ((ε * ∑ j : Fin n, |A row j| : ℚ) : ℝ)) := by
        exact_mod_cast h
      rw [← rational_mulVec_cast A x row]
      simpa [Matrix.map_apply, Rat.castHom] using hreal
    · have hreal :
          (((|(∑ j : Fin n, x j) - 1| : ℚ) : ℝ) ≤
            (((n : ℚ) * ε : ℚ) : ℝ)) := by
        exact_mod_cast hmass
      simpa only [Rat.cast_mul, Rat.cast_sum,
        Rat.cast_abs, Rat.cast_sub, Rat.cast_one,
        Rat.cast_natCast] using hreal

/-- A real point at one tolerance has a rational approximation at any
strictly larger rational tolerance. -/
theorem rationalNormalizedRelaxed_real_to_rational
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (ε η : ℚ) (hη : 0 < η)
    (y : Fin n → ℝ)
    (hy : normalizedEqualityRelaxed
      (A.map (Rat.castHom ℝ))
      (fun row => (b row : ℝ))
      (ε : ℝ) y) :
    ∃ q : Fin n → ℚ,
      normalizedEqualityRelaxed A b (ε + η) q := by
  classical
  have hηreal : (0 : ℝ) < (η : ℝ) := by
    exact_mod_cast hη
  have hnear (j : Fin n) :
      ∃ q : ℚ, |(q : ℝ) - y j| ≤ (η : ℝ) := by
    obtain ⟨q, hlow, hhigh⟩ :=
      exists_rat_btwn
        (show y j - (η : ℝ) < y j + (η : ℝ) by linarith)
    refine ⟨q, abs_le.mpr ?_⟩
    constructor <;> linarith
  choose q hq using hnear
  have hreal := normalizedEqualityRelaxed_of_close_relaxed
    (A.map (Rat.castHom ℝ))
    (fun row => (b row : ℝ))
    (ε : ℝ) (η : ℝ) y
    (fun j => (q j : ℝ)) hy hq
  refine ⟨q, ?_⟩
  apply (rationalNormalizedRelaxed_cast_iff
    A b (ε + η) q).mp
  simpa only [Rat.cast_add] using hreal

/-- An infeasible rational normalized LP has no real point at half
the input-relative gap. The half step leaves room for a rational
approximation, including in lower-dimensional cases. -/
theorem rationalNormalized_noRealRelaxationAtHalfInputGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hinfeasible : ¬ ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1)
    (y : Fin n → ℝ) :
    ¬ normalizedEqualityRelaxed
      (A.map (Rat.castHom ℝ))
      (fun row => (b row : ℝ))
      ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ)
      y := by
  intro hy
  have hhalf :
      (0 : ℚ) < rationalNormalizedInputGap A b / 2 := by
    exact half_pos (rationalNormalizedInputGap_pos A b)
  obtain ⟨q, hq⟩ :=
    rationalNormalizedRelaxed_real_to_rational
      A b _ _ hhalf y hy
  have hsum :
      rationalNormalizedInputGap A b / 2 +
        rationalNormalizedInputGap A b / 2 =
          rationalNormalizedInputGap A b := by ring
  rw [hsum] at hq
  exact rationalNormalized_noRelaxationAtInputGap
    A b hinfeasible q hq

/-- An exact rational feasible point yields an explicit real inner
box at the half-gap tolerance. -/
theorem rationalNormalizedRealRelaxation_innerBox
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (x : Fin n → ℚ)
    (hx : (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
      (∑ j : Fin n, x j) = 1) :
    Set.Icc
        (fun j => (x j : ℝ) -
          ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ))
        (fun j => (x j : ℝ) +
          ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ)) ⊆
      {y | normalizedEqualityRelaxed
        (A.map (Rat.castHom ℝ))
        (fun row => (b row : ℝ))
        ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ)
        y} := by
  have hxrat : normalizedEqualityRelaxed A b 0 x :=
    (normalizedEqualityRelaxed_zero_iff A b x).mpr hx
  have hxreal :
      normalizedEqualityRelaxed
        (A.map (Rat.castHom ℝ))
        (fun row => (b row : ℝ))
        0 (fun j => (x j : ℝ)) := by
    simpa only [Rat.cast_zero] using
      (rationalNormalizedRelaxed_cast_iff
        A b 0 x).mpr hxrat
  obtain ⟨hnonnegative, hrows, hmass⟩ :=
    (normalizedEqualityRelaxed_zero_iff
      (A.map (Rat.castHom ℝ))
      (fun row => (b row : ℝ))
      (fun j => (x j : ℝ))).mp hxreal
  exact normalizedEqualityRelaxed_innerBox
    (A.map (Rat.castHom ℝ))
    (fun row => (b row : ℝ))
    ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ)
    (fun j => (x j : ℝ))
    hnonnegative hrows hmass

/-- Rational normalized feasibility is equivalent to nonemptiness of
the real relaxation at the explicit half-gap tolerance. -/
theorem rationalNormalizedFeasible_iff_realHalfGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    (∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1) ↔
      ∃ y : Fin n → ℝ,
        normalizedEqualityRelaxed
          (A.map (Rat.castHom ℝ))
          (fun row => (b row : ℝ))
          ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ)
          y := by
  constructor
  · rintro ⟨x, hx⟩
    let ε : ℝ :=
      ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ)
    have hε : 0 ≤ ε := by
      dsimp [ε]
      exact_mod_cast
        (le_of_lt (half_pos (rationalNormalizedInputGap_pos A b)))
    have hmem :
        (fun j => (x j : ℝ)) ∈
          Set.Icc (fun j => (x j : ℝ) - ε)
            (fun j => (x j : ℝ) + ε) := by
      constructor <;> intro j <;> dsimp <;> linarith
    exact ⟨fun j => (x j : ℝ),
      rationalNormalizedRealRelaxation_innerBox
        A b x hx hmem⟩
  · rintro ⟨y, hy⟩
    by_contra hinfeasible
    exact rationalNormalized_noRealRelaxationAtHalfInputGap
      A b hinfeasible y hy

/-- The half-gap coordinate box around any rational point has
positive real volume. Feasibility places it inside the relaxation. -/
theorem rationalNormalizedInputGap_innerBox_volume_pos
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (x : Fin n → ℚ) :
    0 < (MeasureTheory.volume
      (Set.Icc
        (fun j => (x j : ℝ) -
          ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ))
        (fun j => (x j : ℝ) +
          ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ)))).toReal := by
  have hε :
      (0 : ℝ) <
        ((rationalNormalizedInputGap A b / 2 : ℚ) : ℝ) := by
    exact_mod_cast
      (half_pos (rationalNormalizedInputGap_pos A b))
  exact normalizedEqualityRelaxed_innerBox_volume_pos
    (fun j => (x j : ℝ)) _ hε

end SymPlGH.Core
