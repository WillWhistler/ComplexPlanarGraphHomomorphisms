module

public import Mathlib

/-!
# Pfaffians over the exact coefficient field

The normalized permutation formula is used for the signed perfect-matching
expansion.  In the FKT evaluator the matrix size is even and the
coefficient field has characteristic zero.  We keep the definition generic
over a field so the algebraic proofs do not depend on a chosen presentation
of algebraic numbers.

The two index maps and the formula are adapted from
`OAI/Combinatorics/StripMass/RestrictedDiagrams.lean` in the OpenAI math
repository (Apache 2.0).  No code from that repository is imported.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section
open Finset

/-- First endpoint of the `i`th consecutive pair in `Fin n`. -/
def pairFirst (n : ℕ) (i : Fin (n / 2)) : Fin n :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

/-- Second endpoint of the `i`th consecutive pair in `Fin n`. -/
def pairSecond (n : ℕ) (i : Fin (n / 2)) : Fin n :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- The normalized signed sum over ordered pairings. For even size in
characteristic zero it is the usual Pfaffian. -/
def pfaffian {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) : K :=
  (2 ^ (n / 2) * (Nat.factorial (n / 2) : K))⁻¹ *
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
      ∏ i : Fin (n / 2), M (σ (pairFirst n i)) (σ (pairSecond n i))

/-- Relabelling vertices changes the Pfaffian by the sign of the
relabeling. This holds directly at the level of the signed sum. -/
theorem reindex {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (τ : Equiv.Perm (Fin n)) :
    pfaffian (fun i j => M (τ i) (τ j)) =
      (Equiv.Perm.sign τ : ℤ) * pfaffian M := by
  classical
  unfold pfaffian
  have hsign : ((Equiv.Perm.sign τ : ℤ) : K) *
      ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  have hs :
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) *
        ∏ i : Fin (n / 2), M (τ (σ (pairFirst n i))) (τ (σ (pairSecond n i)))) =
      ((Equiv.Perm.sign τ : ℤ) : K) *
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) *
          ∏ i : Fin (n / 2), M (σ (pairFirst n i)) (σ (pairSecond n i)) := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ ?_
    intro σ
    change _ = ((Equiv.Perm.sign τ : ℤ) : K) *
      (((Equiv.Perm.sign (τ * σ) : ℤ) : K) *
        ∏ i : Fin (n / 2), M ((τ * σ) (pairFirst n i)) ((τ * σ) (pairSecond n i)))
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, map_mul,
      Units.val_mul, Int.cast_mul]
    rw [← mul_assoc, ← mul_assoc, hsign, one_mul]
  rw [hs]
  ring

/-- Pfaffians commute with maps of exact coefficient fields. -/
theorem map {K L : Type*} [Field K] [Field L] {n : ℕ}
    (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) :
    pfaffian (M.map f) = f (pfaffian M) := by
  classical
  unfold pfaffian
  simp only [Matrix.map_apply, map_mul, map_inv₀, map_sum]
  congr 1
  · simp only [map_pow, map_natCast, map_ofNat]
  · apply sum_congr rfl
    intro σ _
    simp only [map_prod, map_intCast]

end

end SymPlGH.Algorithm.Pfaffian
