module

public import SymPlGH.Paper.Section46WeightedSwapToggle

/-!
# Homogeneous sums of doubled Clifford monomials

Multiplication by the sum of the generators moves a subset one step up or
down in cardinality. The resulting recurrence realizes each homogeneous
sum in any subalgebra containing the sum of the doubled generators.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted.Swap

open Matrix Finset Clifford
open scoped Kronecker

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {γ : K → Matrix I I ℂ}

/-- The elementary symmetric sum of degree `n` in the doubled generators. -/
def elementary (γ : K → Matrix I I ℂ) (n : ℕ) : Matrix (I × I) (I × I) ℂ :=
  ∑ s : Finset K, if s.card = n then doubleWord γ s else 0

/-- Number of ways to increase a subset of size `n-1` to size `n`. -/
def upCount (K : Type) [Fintype K] (n : ℕ) : ℂ :=
  if n = 0 then 0 else ((Fintype.card K - (n - 1) : ℕ) : ℂ)

private theorem count_toggles {M : Type} [AddCommMonoid M] [Module ℂ M]
    (s : Finset K) (n : ℕ) (x : M) :
    (∑ i : K, if (toggle i s).card = n then x else 0) =
      ((n + 1 : ℕ) : ℂ) • (if s.card = n + 1 then x else 0) +
        upCount K n • (if s.card = n - 1 then x else 0) := by
  calc
    _ = ∑ i : K, if i ∈ s then (if s.card = n + 1 then x else 0)
        else (if s.card + 1 = n then x else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · have hc : (s.erase i).card = n ↔ s.card = n + 1 := by
          have := Finset.card_erase_add_one hi
          omega
        simp only [toggle, ite_eq_left hi, hc]
      · simp only [toggle, ite_eq_right hi, Finset.card_insert_of_notMem hi]
    _ = _ := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, filter_mem_eq_inter, univ_inter]
      have hc : {i ∈ (univ : Finset K) | i ∉ s} = sᶜ := by ext; simp
      rw [hc, card_compl, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]
      congr 1
      · by_cases hs : s.card = n + 1 <;> simp [hs]
      · cases n with
        | zero => simp [upCount]
        | succ n =>
          by_cases hs : s.card = n <;> simp [upCount, hs]

theorem elementary_recurrence (h : IsClifford γ) (n : ℕ) :
    (∑ i, doubleGen γ i) * elementary γ n =
      ((n + 1 : ℕ) : ℂ) • elementary γ (n + 1) +
        upCount K n • elementary γ (n - 1) := by
  unfold elementary
  rw [Finset.sum_mul]
  calc
    _ = ∑ i, ∑ s : Finset K, if (toggle i s).card = n then doubleWord γ s else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      let e : Finset K ≃ Finset K :=
        ⟨toggle i, toggle i, toggle_involutive i, toggle_involutive i⟩
      refine Fintype.sum_equiv e _ _ fun s => ?_
      change _ = if (toggle i (toggle i s)).card = n then doubleWord γ (toggle i s) else 0
      rw [toggle_involutive i s, mul_ite, mul_zero, doubleGen_mul_doubleWord h]
    _ = _ := by
      rw [Finset.sum_comm, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => count_toggles s n (doubleWord γ s)

theorem elementary_zero (γ : K → Matrix I I ℂ) : elementary γ 0 = 1 := by
  simp only [elementary, card_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    doubleWord, word, Finset.toList_empty, List.map_nil, List.prod_nil, Matrix.one_kronecker_one]

theorem elementary_mem (h : IsClifford γ) {S : Subalgebra ℂ (Matrix (I × I) (I × I) ℂ)}
    (hS : ∑ i, doubleGen γ i ∈ S) (n : ℕ) : elementary γ n ∈ S := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [elementary_zero]
      exact S.one_mem
    | succ n =>
      have hm := S.mul_mem hS (ih n (Nat.lt_succ_self n))
      rw [elementary_recurrence h] at hm
      have hs := S.sub_mem hm (S.smul_mem (ih (n - 1) (by omega)) (upCount K n))
      rw [add_sub_cancel_right] at hs
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simpa only [inv_smul_smul₀ hn] using S.smul_mem hs ((n + 1 : ℕ) : ℂ)⁻¹

end SymPlGH.Paper.MatchgateCycles.Weighted.Swap
