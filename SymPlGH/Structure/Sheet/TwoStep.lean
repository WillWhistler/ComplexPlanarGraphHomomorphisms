module

public import SymPlGH.Structure.Sheet.ProbeArithmetic

/-!
# The normalized two-step path in the `2`-adic norm

Corollary 4.6 and Theorem 25.5, ordinary mode: the table `N N` normalized by its
diagonal. Let `N(x, y) = Λ ∏_j τ_j(s_j, u_j)` where `s, u` are the words
of `x, y` and `τ_j(s, u)` is `2^{α_j}` at equal bits and `2^{β_j}` at
different bits, `α_j ≠ β_j`. With fibres of one size `t` over pairs of a
core label and a word, summing over the middle colour gives
`(N N)(x, y) = t |C| Λ² ∏_j σ_j(s_j, u_j)` with `σ_j` the sum over the
middle bit. In the `2`-adic norm each `σ_j` contributes a constant at equal
bits and the same constant times `2^{-g_j}`, `g_j ≥ 1`, at different bits
(`twoNorm_axis`). Hence the `2`-adic norm of `N N` is a nonzero constant
times `2^{-dist(x, y)}`, with `dist(x, y) = ∑_{j : s_j ≠ u_j} g_j`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open scoped BigOperators

/-- The axis factor of the separated table: `2^α` at equal bits, `2^β` at
different bits. -/
def axisFactor (α β : ℤ) (s u : Bool) : ℚ := if s = u then (2 : ℚ) ^ α else 2 ^ β

/-- The sum over the middle bit. -/
theorem axisFactor_twoStep {α β : ℤ} (h : α ≠ β) :
    ∃ K : ℚ, K ≠ 0 ∧ ∃ g : ℕ, 0 < g ∧ ∀ s u : Bool,
      twoNorm (∑ b : Bool, axisFactor α β s b * axisFactor α β b u) =
        K * (if s = u then 1 else (2⁻¹ : ℚ) ^ g) := by
  obtain ⟨K, hK, g, hg, equal, different⟩ := twoNorm_axis h
  refine ⟨K, hK, g, hg, fun s u => ?_⟩
  cases s <;> cases u <;> simp [axisFactor, equal, different, add_comm]

variable {q : ℕ} {C E : Type} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]

/-- The separated table on colours with words `word`. -/
def separatedTable (word : Fin q → E → Bool) (Λ : ℚ) (α β : E → ℤ) (x y : Fin q) : ℚ :=
  Λ * ∏ j, axisFactor (α j) (β j) (word x j) (word y j)

/-- Corollary 4.6 and Theorem 25.5, ordinary mode: the `2`-adic norm of the two-step path of
the separated table is a nonzero constant times `2^{-dist}`, where `dist`
vanishes exactly on pairs of equal words. -/
theorem twoNorm_twoStep (core : Fin q → C) (word : Fin q → E → Bool) (t : ℕ) (tpos : t ≠ 0)
    (fibre : ∀ a s, (Finset.univ.filter fun x => core x = a ∧ word x = s).card = t)
    [Nonempty C] (Λ : ℚ) (hΛ : Λ ≠ 0) (α β : E → ℤ) (separated : ∀ j, α j ≠ β j) :
    ∃ K : ℚ, K ≠ 0 ∧ ∃ g : E → ℕ, (∀ j, 0 < g j) ∧ ∀ x y,
      twoNorm (∑ z, separatedTable word Λ α β x z * separatedTable word Λ α β z y) =
        K * (2⁻¹ : ℚ) ^ (∑ j, if word x j = word y j then 0 else g j) := by
  choose K hK g hg axis using fun j => axisFactor_twoStep (separated j)
  refine ⟨twoNorm (t * Fintype.card C * Λ ^ 2) * ∏ j, K j, mul_ne_zero
    (twoNorm_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast tpos)
      (by exact_mod_cast Fintype.card_ne_zero)) (pow_ne_zero 2 hΛ)))
    (Finset.prod_ne_zero_iff.mpr fun j _ => hK j), g, hg, fun x y => ?_⟩
  have sum : (∑ z, separatedTable word Λ α β x z * separatedTable word Λ α β z y) =
      t * Fintype.card C * Λ ^ 2 *
        ∏ j, ∑ b : Bool, axisFactor (α j) (β j) (word x j) b * axisFactor (α j) (β j) b (word y j) := by
    have labels := sum_labels (M := ℚ) core word t fibre (fun (_ : C) w =>
      (Λ * ∏ j, axisFactor (α j) (β j) (word x j) (w j)) *
        (Λ * ∏ j, axisFactor (α j) (β j) (w j) (word y j)))
    simp only [separatedTable]
    rw [labels, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
      Fintype.prod_sum (fun j b => axisFactor (α j) (β j) (word x j) b *
        axisFactor (α j) (β j) b (word y j))]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.prod_mul_distrib]
    ring
  have power : (∏ j, (if word x j = word y j then (1 : ℚ) else (2⁻¹ : ℚ) ^ g j)) =
      (2⁻¹ : ℚ) ^ (∑ j, if word x j = word y j then 0 else g j) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [sum, map_mul, map_prod]
  simp only [axis]
  rw [Finset.prod_mul_distrib, power]
  ring

omit [DecidableEq E] in
/-- The exponent of the two-step path vanishes exactly on equal words. -/
theorem twoStepDistance_eq_zero_iff {g : E → ℕ} (hg : ∀ j, 0 < g j) (s u : E → Bool) :
    (∑ j, if s j = u j then 0 else g j) = 0 ↔ s = u := by
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext j
    have := h j (Finset.mem_univ j)
    split_ifs at this with e
    · exact e
    · exact absurd this (hg j).ne'
  · rintro rfl j _
    simp

end SymPlGH.Structure
