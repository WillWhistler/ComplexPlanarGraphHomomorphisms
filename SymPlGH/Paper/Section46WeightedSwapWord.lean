module

public import SymPlGH.Paper.Section46WeightedSwapDefs

/-!
# Trace orthogonality of Clifford monomials

Conjugation by a generator acts on each monomial by a sign. For an even number
of generators the signs separate the subsets. Thus distinct monomials are
orthogonal for the bilinear trace pairing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted.Swap

open Matrix Finset Clifford

variable {I K : Type} [Fintype I] [DecidableEq I] [DecidableEq K]
  {γ : K → Matrix I I ℂ}

/-- A choice of ordering for the product over a subset of generators. -/
def word (γ : K → Matrix I I ℂ) (s : Finset K) : Matrix I I ℂ :=
  (s.toList.map γ).prod

theorem gen_sq (h : IsClifford γ) (i : K) : γ i * γ i = 1 := by
  have hi := h i i
  rw [ite_eq_left rfl, ← two_smul ℂ] at hi
  exact smul_right_injective _ two_ne_zero hi

theorem gen_anticomm (h : IsClifford γ) {i j : K} (hij : i ≠ j) :
    γ i * γ j = -(γ j * γ i) := by
  have hij' := h i j
  rw [ite_eq_right hij] at hij'
  exact eq_neg_of_add_eq_zero_left hij'

private theorem gen_conj (h : IsClifford γ) (i j : K) :
    γ i * γ j * γ i = (if i = j then (1 : ℂ) else -1) • γ j := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, gen_sq h, one_mul, one_smul]
  · rw [ite_eq_right hij, gen_anticomm h hij, neg_mul, mul_assoc, gen_sq h, mul_one,
        neg_one_smul]

private theorem conj_prod (h : IsClifford γ) (i : K) (l : List K) (hl : l.Nodup) :
    γ i * (l.map γ).prod * γ i =
      ((-1 : ℂ) ^ l.length * (if i ∈ l then -1 else 1)) • (l.map γ).prod := by
  induction l with
  | nil => simp [gen_sq h]
  | cons j t ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc
      _ = (γ i * γ j * γ i) * (γ i * (t.map γ).prod * γ i) := by
        simp only [mul_assoc]
        rw [← mul_assoc (γ i) (γ i), gen_sq h, one_mul]
      _ = _ := by
        rw [gen_conj h, ih ht, smul_mul_smul_comm]
        congr 1
        by_cases hij : i = j
        · subst j
          simp [hj, pow_succ]
        · simp [hij, pow_succ]

private theorem square_prod (h : IsClifford γ) (l : List K) (hl : l.Nodup) :
    (l.map γ).prod * (l.map γ).prod =
      ((-1 : ℂ) ^ l.length.choose 2) • (1 : Matrix I I ℂ) := by
  induction l with
  | nil => simp
  | cons i t ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, conj_prod h i t ht, ite_eq_right hi, mul_one, smul_mul_assoc,
      ih ht, smul_smul, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]

theorem word_sq (h : IsClifford γ) (s : Finset K) :
    word γ s * word γ s = ((-1 : ℂ) ^ s.card.choose 2) • (1 : Matrix I I ℂ) := by
  simpa only [word, length_toList] using square_prod h s.toList s.nodup_toList

/-- The sign of conjugation by the generator indexed by `i`. -/
def conjSign (s : Finset K) (i : K) : ℂ :=
  (-1 : ℂ) ^ s.card * (if i ∈ s then -1 else 1)

theorem conj_word (h : IsClifford γ) (i : K) (s : Finset K) :
    γ i * word γ s * γ i = conjSign s i • word γ s := by
  simpa only [word, conjSign, length_toList, mem_toList] using
    conj_prod h i s.toList s.nodup_toList

variable [Fintype K]

/-- Two subsets with the same conjugation signs coincide. If their parities
differ they must be complements, impossible in even dimension. -/
theorem conjSign_injective (hK : Even (Fintype.card K)) :
    Function.Injective (conjSign (K := K)) := by
  intro s t h
  by_cases he : (-1 : ℂ) ^ s.card = (-1 : ℂ) ^ t.card
  · ext i
    have hi := congrFun h i
    simp only [conjSign, he] at hi
    have ht : (-1 : ℂ) ^ t.card ≠ 0 := by simp
    have heq := mul_left_cancel₀ ht hi
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [hs, ht] at heq ⊢ <;> norm_num at heq
  · have hc : s = tᶜ := by
      ext i
      have hi := congrFun h i
      rw [mem_compl]
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
        simp [conjSign, hs, ht] at hi ⊢ <;> contradiction
    have hp : (-1 : ℂ) ^ s.card * (-1 : ℂ) ^ t.card = 1 := by
      rw [← pow_add, hc, card_compl_add_card, hK.neg_one_pow]
    have ht : (-1 : ℂ) ^ t.card * (-1 : ℂ) ^ t.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    exact (he (mul_right_cancel₀ (by simp) (hp.trans ht.symm))).elim

theorem trace_word_mul_of_ne (h : IsClifford γ) (hK : Even (Fintype.card K))
    {s t : Finset K} (hst : s ≠ t) : trace (word γ s * word γ t) = 0 := by
  by_contra hne
  apply hst
  apply conjSign_injective hK
  funext i
  apply mul_right_cancel₀ hne
  have hc := trace_mul_comm (γ i * word γ s) (γ i * word γ t)
  rw [← mul_assoc, ← mul_assoc (γ i * word γ t), conj_word h, conj_word h,
      smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul, trace_mul_comm (word γ t)] at hc
  exact hc

end SymPlGH.Paper.MatchgateCycles.Weighted.Swap
