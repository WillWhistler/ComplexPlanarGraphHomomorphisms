module

public import SymPlGH.Problem.Odd.OddFieldCyclotomicBlocks

/-!
# Cyclotomic covariance of an odd-field block

An automorphism of the combined field fixes the forward and conjugate
two-primary tables. The power on its odd-prime weights gives the
normalized matrix power on any closed class, with an explicit scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [Algebra ℚ K]

/-- The conjugating action on the normalized class entry over the
combined cyclotomic field. -/
theorem exists_oddCyclotomicNormalizedKernel_conjugateAction
    (e : K →+* ℂ) (t p : ℕ) [IsCyclotomicExtension {2 ^ t * p} ℚ K]
    (prime : p.Prime) (odd : Odd p)
    (L : Matrix I I K) (roots : ∀ x y, L x y ^ (2 ^ t : ℕ) = 1)
    (v : I → K) (vRoots : ∀ x, v x ^ p = 1)
    (C : Finset I) :
    let W : Matrix I I ℂ := fun x y => e (L x y)
    ∃ σ : K ≃ₐ[ℚ] K, (∀ x : K, x ^ (2 ^ t : ℕ) = 1 → σ x = x) ∧
      (∀ x : K, x ^ p = 1 → σ x = x ^ (p - 1)) ∧
      ∀ i j : C,
        e (σ (fieldWeightedHadamardKernel L (twoPowerConjugateTable L t) v i.val j.val /
          ∑ x, v x)) =
        star (normalizedWeightedKernelClass W (fun x => e (v x)) C j i) := by
  intro W
  have copTwo : (2 : ℕ).Coprime p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat
  obtain ⟨σ, fixed, action⟩ := exists_cyclotomic_weight_action K (2 ^ t) p (p - 1)
    (pow_pos Nat.zero_lt_two _) prime.pos (copTwo.pow_left t)
    ((Nat.coprime_self_sub_left prime.one_le).mpr (Nat.coprime_one_left p))
  refine ⟨σ, fixed, action, ?_⟩
  intro i j
  apply normalizedWeightedKernelClass_conjugateAction L (twoPowerConjugateTable L t) e W
    (fun _ _ => rfl) (twoPowerConjugateTable_embed L e t roots) σ.toRingHom
    (fun x y => fixed _ (roots x y))
    (fun x y => fixed _ (twoPowerConjugateTable_root L t roots x y)) v
    ?_ C i j
  intro x
  change e (σ (v x)) = star (e (v x))
  rw [action _ (vRoots x), map_pow]
  apply complex_pow_pred_eq_star_of_root prime.pos
  rw [← map_pow, vRoots, map_one]

/-- The positive coprime power action on the normalized class entry.
The original exact weight sum and its Galois image both appear in
the scalar. -/
theorem exists_oddCyclotomicNormalizedKernel_powerAction
    [Nonempty I] (e : K →+* ℂ) (t p : ℕ)
    [IsCyclotomicExtension {2 ^ t * p} ℚ K]
    (prime : p.Prime) (odd : Odd p) (m : ℕ) (coprime : m.Coprime p)
    (L : Matrix I I K) (roots : ∀ x y, L x y ^ (2 ^ t : ℕ) = 1)
    (v : I → K) (vRoots : ∀ x, v x ^ p = 1)
    (hadamard : Matrix.IsHadamard (fun x y => e (L x y) : Matrix I I ℂ))
    (C : Finset I)
    (closed : let W : Matrix I I ℂ := fun x y => e (L x y)
      ∀ i j, i ∈ C → j ∉ C → weightedHadamardKernel W (fun x => e (v x)) i j = 0)
    (sumLive : (∑ x, e (v x)) ≠ 0) :
    let W : Matrix I I ℂ := fun x y => e (L x y)
    let s : K := ∑ x, v x
    let B := fieldWeightedHadamardKernel L (twoPowerConjugateTable L t) v
    let R := normalizedWeightedKernelClass W (fun x => e (v x)) C
    ∃ σ : K ≃ₐ[ℚ] K, (∀ x : K, x ^ (2 ^ t : ℕ) = 1 → σ x = x) ∧
      (∀ x : K, x ^ p = 1 → σ x = x ^ m) ∧
      ∀ i j : C, e (σ (B i.val j.val / s)) =
        ((e s) ^ m / ((Fintype.card I : ℂ) ^ (m - 1) * e (σ s))) * (R ^ m) i j := by
  intro W s B R
  have mPos : 0 < m := by
    by_contra! hm
    have zero : m = 0 := Nat.eq_zero_of_le_zero hm
    rw [zero, Nat.coprime_zero_left] at coprime
    exact prime.ne_one coprime
  have mRead : m - 1 + 1 = m := Nat.sub_add_cancel mPos
  have copTwo : (2 : ℕ).Coprime p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat
  obtain ⟨σ, fixed, action⟩ := exists_cyclotomic_weight_action K (2 ^ t) p m
    (pow_pos Nat.zero_lt_two _) prime.pos (copTwo.pow_left t) coprime
  have power (x : I) : e (σ (v x)) = (e (v x)) ^ (m - 1 + 1) := by
    rw [mRead, action _ (vRoots x), map_pow]
  have readS : e s = ∑ x, e (v x) := map_sum e _ _
  have sLive : e s ≠ 0 := readS.symm ▸ sumLive
  have sigmaLive : e (σ s) ≠ 0 := by
    rw [map_ne_zero, map_ne_zero]
    exact (map_ne_zero e).mp sLive
  have cardLive : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨σ, fixed, action, ?_⟩
  intro i j
  have read := normalizedWeightedKernelClass_pow_succ_of_fieldAction L
    (twoPowerConjugateTable L t) e W hadamard (fun _ _ => rfl)
    (twoPowerConjugateTable_embed L e t roots) σ.toRingHom (fun x y => fixed _ (roots x y))
    (fun x y => fixed _ (twoPowerConjugateTable_root L t roots x y)) v
    (m - 1) power C closed i j
  change (R ^ (m - 1 + 1)) i j =
    ((Fintype.card I : ℂ) ^ (m - 1) / (∑ x, e (v x)) ^ (m - 1 + 1)) *
      e (σ (B i.val j.val)) at read
  rw [mRead, ← readS] at read
  have ratioRead : e (σ (B i.val j.val / s)) = e (σ (B i.val j.val)) / e (σ s) := by
    rw [map_div₀, map_div₀]
  rw [ratioRead, read]
  field_simp [sLive, sigmaLive, cardLive]

end SymPlGH.TwoSorted
