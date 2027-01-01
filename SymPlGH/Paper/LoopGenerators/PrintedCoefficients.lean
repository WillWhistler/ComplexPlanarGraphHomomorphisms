module

public import SymPlGH.Paper.LoopGenerators.GradeWordLengths

/-!
# Lemma 44.6 with `K` entries, `N` vectors and row sums at most `s`, and the inequality (44.nnrm)

* `small_coefficients_printed`: Lemma 44.6 for `N` integer vectors with `K` entries whose absolute row sums are at
  most a number `s ≥ 1`: an integer combination `u` of them is `∑ x_i v_i` with
  `|x_i| ≤ s^K (1 + ‖u‖ + N s^(K+1))`; `small_coefficients_printed_int` for an integer `s`.
* `nnrm_ineq`: the inequality `(n_num² ℓ_cut^(n_num²))^(n_num²) ℓ_cut ≤ n_nrm` of Section 44.6 for positive
  integers `n_num` and `ℓ_cut`, with `n_nrm` the number `normBound` with which the lengths of Step 4 of the proof of
  Theorem 44.4 are formed (`nnrm_ineq'` for the closed formula `nnrm`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

/-- **Lemma 44.6 (small coefficients).** Let `N` integer vectors `v i` with `K` entries be given, the absolute
values of the entries of each having a sum at most `s`, where `s ≥ 1`, and let `u` be an integer combination of
them, the absolute values of whose entries have the sum `‖u‖`. Then `u = ∑ x_i v_i` with integers `x_i` of
absolute value at most `s^K (1 + ‖u‖ + N s^(K+1))`. -/
theorem small_coefficients_printed {K N : ℕ} (v : Fin N → Fin K → ℤ) {s : ℝ} (hs : 1 ≤ s)
    (hv : ∀ i, ((∑ j, |v i j| : ℤ) : ℝ) ≤ s) {u : Fin K → ℤ} (hu : ∃ y : Fin N → ℤ, u = ∑ i, y i • v i) :
    ∃ x : Fin N → ℤ, u = ∑ i, x i • v i ∧
      ∀ i, ((|x i| : ℤ) : ℝ) ≤ s ^ K * (1 + ((∑ j, |u j| : ℤ) : ℝ) + N * s ^ (K + 1)) :=
  small_coefficients_real v hs hv hu

/-- **Lemma 44.6 (small coefficients)** for an integer bound `s ≥ 1` on the absolute row sums. -/
theorem small_coefficients_printed_int {K N : ℕ} (v : Fin N → Fin K → ℤ) {s : ℤ} (hs : 1 ≤ s)
    (hv : ∀ i, ∑ j, |v i j| ≤ s) {u : Fin K → ℤ} (hu : ∃ y : Fin N → ℤ, u = ∑ i, y i • v i) :
    ∃ x : Fin N → ℤ, u = ∑ i, x i • v i ∧
      ∀ i, |x i| ≤ s ^ K * (1 + ∑ j, |u j| + N * s ^ (K + 1)) :=
  small_coefficients v hs hv hu

/-- **The inequality (44.nnrm)** for the closed formula `n_nrm = c^a + (a c^a)^a a (c^a + a² c^(a+1))`, `a = k²`:
`(a c^a)^a c ≤ n_nrm` for positive integers `k = n_num` and `c = ℓ_cut`. -/
theorem nnrm_ineq' {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) : (k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * c ≤ nnrm k c := by
  unfold nnrm
  set a := k ^ 2 with ha
  have ha1 : 1 ≤ a := Nat.one_le_pow _ _ hk
  have hc1 : c ≤ c ^ (a + 1) := by
    calc c = c ^ 1 := (pow_one c).symm
      _ ≤ c ^ (a + 1) := Nat.pow_le_pow_right hc (by omega)
  have h1 : c ≤ a * (c ^ a + a ^ 2 * c ^ (a + 1)) := by
    have : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ ha1
    calc c ≤ c ^ (a + 1) := hc1
      _ ≤ a ^ 2 * c ^ (a + 1) := Nat.le_mul_of_pos_left _ this
      _ ≤ c ^ a + a ^ 2 * c ^ (a + 1) := Nat.le_add_left _ _
      _ ≤ a * (c ^ a + a ^ 2 * c ^ (a + 1)) := Nat.le_mul_of_pos_left _ ha1
  calc (a * c ^ a) ^ a * c ≤ (a * c ^ a) ^ a * (a * (c ^ a + a ^ 2 * c ^ (a + 1))) := Nat.mul_le_mul_left _ h1
    _ = (a * c ^ a) ^ a * a * (c ^ a + a ^ 2 * c ^ (a + 1)) := by ring
    _ ≤ c ^ a + (a * c ^ a) ^ a * a * (c ^ a + a ^ 2 * c ^ (a + 1)) := Nat.le_add_left _ _

/-- **The inequality (44.nnrm)**: `(n_num² ℓ_cut^(n_num²))^(n_num²) ℓ_cut ≤ n_nrm` for positive integers
`n_num = k` and `ℓ_cut = c`, with `n_nrm` the number `normBound k c` with which the lengths `l_gw` and `n_der` of
Step 4 of the proof of Theorem 44.4 are formed. -/
theorem nnrm_ineq {k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) :
    (k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * c ≤ LoopGraph.normBound k c := by
  rw [normBound_eq_nnrm hc]
  exact nnrm_ineq' hk hc

end SymPlGH.Decision.Loops
