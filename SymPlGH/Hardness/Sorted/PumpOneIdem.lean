module

public import SymPlGH.Hardness.Sorted.PumpRank

/-!
# Normalized pumps and their entrywise powers are pumps

See Section 28. A matrix with the properties of a normalized pump
(`NormalizedPump`: entries in `[0,1]`, positive semidefinite, diagonal `0`
or `1`, an entry strictly between `0` and `1`) is a pump: if all its
positive eigenvalues were equal, `Y² = s Y`, and then the row of least
row sum among the rows meeting the middle entry has row sum `s` and
entries in `{0,1}`, which forces the middle entry into `{0,1}`.
Entrywise powers of a normalized pump are again normalized pumps.

* `NormalizedPump.isPump`.
* `NormalizedPump.hpow`, `NormalizedPump.isPump_hpow`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset SymPlGH.FiniteType
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace NormalizedPump

variable {Y : Matrix ι ι ℝ} (hY : NormalizedPump Y)
include hY

/-- **A normalized pump is a pump.** -/
theorem isPump : IsPump Y := by
  by_contra hnp
  obtain ⟨s, hs⟩ := exists_sq_eq_smul_of_not_isPump Y hY.nonneg hY.psd hnp
  have hsym := symm_of_posSemidef hY.psd
  have sq : ∀ i j, ∑ k, Y i k * Y k j = s * Y i j := fun i j => by
    have := congrFun (congrFun hs i) j
    simpa [Matrix.mul_apply, Matrix.smul_apply] using this
  obtain ⟨i0, j0, hpos, hlt⟩ := hY.mid
  -- the diagonal at a row with a positive entry is one
  have diag1 : ∀ i k, 0 < Y i k → Y i i = 1 := fun i k h => by
    rcases hY.diag i with h0 | h1
    · rw [row_zero_of_diag hY.psd h0 k] at h; exact absurd h (lt_irrefl 0)
    · exact h1
  have hi0 : Y i0 i0 = 1 := diag1 i0 j0 hpos
  have hspos : 0 < s := by
    have h := sq i0 i0
    rw [hi0, mul_one] at h
    rw [← h]
    have : Y i0 i0 * Y i0 i0 ≤ ∑ k, Y i0 k * Y k i0 :=
      Finset.single_le_sum (f := fun k => Y i0 k * Y k i0)
        (fun k _ => mul_nonneg (hY.nonneg _ _) (hY.nonneg _ _)) (Finset.mem_univ i0)
    rw [hi0] at this; linarith
  -- the rows meeting `i0`
  let S : Finset ι := univ.filter fun k => 0 < Y i0 k
  have hS0 : i0 ∈ S := by simp [S, hi0]
  -- closure: a positive entry in a row of `S` stays in `S`
  have close : ∀ k p, k ∈ S → 0 < Y k p → p ∈ S := by
    intro k p hk hkp
    have hk' : 0 < Y i0 k := (Finset.mem_filter.mp hk).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := sq i0 p
    have : Y i0 k * Y k p ≤ ∑ m, Y i0 m * Y m p :=
      Finset.single_le_sum (f := fun m => Y i0 m * Y m p)
        (fun m _ => mul_nonneg (hY.nonneg _ _) (hY.nonneg _ _)) (Finset.mem_univ k)
    have hprod : 0 < Y i0 k * Y k p := mul_pos hk' hkp
    rw [h] at this
    by_contra hn
    push Not at hn
    have h0 : Y i0 p = 0 := le_antisymm hn (hY.nonneg _ _)
    rw [h0, mul_zero] at this
    linarith
  let ρ : ι → ℝ := fun k => ∑ p, Y k p
  obtain ⟨k, hkS, hkmin⟩ := S.exists_min_image ρ ⟨i0, hS0⟩
  have hk' : 0 < Y i0 k := (Finset.mem_filter.mp hkS).2
  have hkk : Y k k = 1 := diag1 k i0 (by rw [hsym]; exact hk')
  have hρpos : 0 < ρ k := by
    have : Y k k ≤ ρ k := Finset.single_le_sum (fun p _ => hY.nonneg k p) (Finset.mem_univ k)
    rw [hkk] at this; linarith
  -- `s ρ_k = ∑_p Y_kp ρ_p ≥ ρ_k²`
  have h1 : s * ρ k = ∑ p, Y k p * ρ p := by
    simp only [ρ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sq k j]
  have h2 : ρ k * ρ k ≤ ∑ p, Y k p * ρ p := by
    have : ρ k * ρ k = ∑ p, Y k p * ρ k := by rw [← Finset.sum_mul]
    rw [this]
    refine Finset.sum_le_sum fun p _ => ?_
    rcases (hY.nonneg k p).eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (hkmin p (close k p hkS h)) (hY.nonneg k p)
  have hsρ : ρ k ≤ s := by
    have := h1 ▸ h2
    nlinarith
  -- `s = ∑_p Y_kp² ≤ ρ_k`, with equality only for entries in `{0,1}`
  have h3 : s = ∑ p, Y k p * Y k p := by
    have h := sq k k
    rw [hkk, mul_one] at h
    rw [← h]
    exact Finset.sum_congr rfl fun p _ => by rw [hsym p k]
  have hgap : ∀ p, 0 ≤ Y k p - Y k p * Y k p := fun p => by
    have := hY.le_one k p; have := hY.nonneg k p; nlinarith
  have hzero : ∑ p, (Y k p - Y k p * Y k p) = 0 := by
    rw [Finset.sum_sub_distrib, ← h3]
    show ρ k - s = 0
    have : s ≤ ρ k := by
      rw [h3]; exact Finset.sum_le_sum fun p _ => by linarith [hgap p]
    linarith
  have h01 : ∀ p, Y k p = 0 ∨ Y k p = 1 := fun p => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hgap p)).mp hzero p (Finset.mem_univ p)
    have : Y k p * (1 - Y k p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  -- the entry at `i0` is one, so the rows of `k` and `i0` agree
  have hki0 : Y k i0 = 1 := by
    rcases h01 i0 with h | h
    · rw [hsym] at h; rw [h] at hk'; exact absurd hk' (lt_irrefl 0)
    · exact h
  have hrow := row_eq_of_diag hY.psd hkk hi0 hki0 j0
  rcases h01 j0 with h | h
  · rw [h] at hrow; rw [← hrow] at hpos; exact lt_irrefl 0 hpos
  · rw [h] at hrow; rw [← hrow] at hlt; exact lt_irrefl 1 hlt

/-- Entrywise powers of a normalized pump are normalized pumps. -/
theorem hpow (l : ℕ) (hl : 1 ≤ l) : NormalizedPump (hpow Y l) := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  refine ⟨fun i j => ?_, fun i j => ?_, hpow_posSemidef hY.psd n, fun i => ?_, ?_, ?_⟩
  · exact pow_nonneg (hY.nonneg i j) (n + 1)
  · exact pow_le_one₀ (hY.nonneg i j) (hY.le_one i j)
  · simp only [Channel.hpow, Matrix.of_apply, hY.diag_pow (n + 1) hl i]; exact hY.diag i
  · obtain ⟨i, hi⟩ := hY.some_one
    exact ⟨i, by simp only [Channel.hpow, Matrix.of_apply, hi, one_pow]⟩
  · obtain ⟨i, j, h0, h1⟩ := hY.mid
    refine ⟨i, j, by simp only [Channel.hpow, Matrix.of_apply]; exact pow_pos h0 (n + 1), ?_⟩
    simp only [Channel.hpow, Matrix.of_apply]
    exact pow_lt_one₀ (hY.nonneg i j) h1 (by omega)

/-- Every positive entrywise power of a normalized pump is a pump. -/
theorem isPump_hpow (l : ℕ) (hl : 1 ≤ l) : IsPump (Channel.hpow Y l) :=
  (hY.hpow l hl).isPump

end NormalizedPump

end SymPlGH.Hardness.Sorted.Channel
