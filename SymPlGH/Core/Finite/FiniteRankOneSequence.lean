module

public import Mathlib

/-!
# Finite rank-one sequences

The vanishing adjacent `2 × 2` minors of a finite sequence force a
geometric progression when the first entry is nonzero. If it is zero,
the only possible nonzero entry is the last one. This is the elementary
sequence step in the symmetric matchgate normal form.
-/

@[expose] public section

namespace SymPlGH.Core

/-- Vanishing adjacent minors give a geometric progression or a final
spike. The hypotheses include every pair of adjacent columns, not just
three consecutive entries. -/
theorem finite_rankOne_geometric_or_last
    {K : Type*} [Field K] (a : ℕ → K) (m : ℕ)
    (hminor : ∀ i j : ℕ, i + 1 ≤ m → j + 1 ≤ m →
      a i * a (j + 1) = a (i + 1) * a j) :
    (∃ c r : K, ∀ i ≤ m, a i = c * r ^ i) ∨
      (∃ c : K, ∀ i ≤ m, a i = if i = m then c else 0) := by
  by_cases hfirst : a 0 = 0
  · right
    have hzero : ∀ i : ℕ, i < m → a i = 0 := by
      intro i
      induction i with
      | zero =>
          intro _
          exact hfirst
      | succ i ih =>
          intro hi
          have hrel := hminor i (i + 1) (by omega) (by omega)
          rw [ih (by omega), zero_mul] at hrel
          exact mul_self_eq_zero.mp hrel.symm
    refine ⟨a m, ?_⟩
    intro i hi
    by_cases him : i = m
    · simp [him]
    · simp [him, hzero i (by omega)]
  · left
    refine ⟨a 0, a 1 / a 0, ?_⟩
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
        have hrel := hminor 0 i (by omega) (by omega)
        calc
          a (i + 1) = (a 0)⁻¹ * (a 0 * a (i + 1)) := by
            simp [hfirst]
          _ = (a 0)⁻¹ * (a 1 * a i) := by rw [hrel]
          _ = a 0 * (a 1 / a 0) ^ (i + 1) := by
            rw [ih (by omega), pow_succ]
            field_simp

/-- The first-order relation used for symmetric matchgate sequences.
The two coefficients cannot both vanish. -/
def HasFiniteFirstOrderRelation
    {K : Type*} [Field K] (a : ℕ → K) (m : ℕ) : Prop :=
  ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
    ∀ i : ℕ, i + 1 ≤ m → u * a i = v * a (i + 1)

/-- A finite sequence has vanishing adjacent minors exactly when it
satisfies a nontrivial constant-coefficient first-order relation. -/
theorem finite_rankOne_iff_firstOrder
    {K : Type*} [Field K] (a : ℕ → K) (m : ℕ) :
    (∀ i j : ℕ, i + 1 ≤ m → j + 1 ≤ m →
      a i * a (j + 1) = a (i + 1) * a j) ↔
      HasFiniteFirstOrderRelation a m := by
  constructor
  · intro hminor
    rcases finite_rankOne_geometric_or_last a m hminor with
        ⟨c, r, hgeom⟩ | ⟨c, hlast⟩
    · refine ⟨r, 1, Or.inr one_ne_zero, ?_⟩
      intro i hi
      rw [hgeom i (by omega), hgeom (i + 1) hi]
      simp [pow_succ]
      ring
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      intro i hi
      rw [hlast i (by omega)]
      have him : i ≠ m := by omega
      simp [him]
  · rintro ⟨u, v, huv, hrec⟩ i j hi hj
    by_cases hv : v = 0
    · have hu : u ≠ 0 := by
        rcases huv with hu | hv'; exact hu; exact False.elim (hv' hv)
      have hzi : a i = 0 := by
        have h := hrec i hi
        rw [hv, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hu
      have hzj : a j = 0 := by
        have h := hrec j hj
        rw [hv, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hu
      simp [hzi, hzj]
    · apply mul_left_cancel₀ hv
      calc
        v * (a i * a (j + 1)) = a i * (v * a (j + 1)) := by ring
        _ = a i * (u * a j) := by rw [hrec j hj]
        _ = (u * a i) * a j := by ring
        _ = v * (a (i + 1) * a j) := by rw [hrec i hi]; ring


end SymPlGH.Core
