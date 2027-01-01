module

public import SymPlGH.Hardness.Sorted.Matchgate
public import SymPlGH.Hardness.Sorted.PumpExtremes

/-!
# Four legs: the four-leg identities give all matchgate identities

A function of four bits whose support has one parity and which satisfies the
four-leg identity and its version after flipping the first bit satisfies all
matchgate identities (`caiFuMatchgateIdentities_of_isFourMatchgate`). With
`isFourMatchgate_of_caiFuMatchgateIdentities` this shows that the two notions
agree at four legs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FourLegMatchgate

open Finset SymPlGH.Bridge SymPlGH.Hardness.Sorted
open scoped symmDiff

variable {K : Type} [Field K]

/-- The matchgate expression at two subsets, read on their indicator vectors. -/
def mgE (f : Bool → Bool → Bool → Bool → K) (a b : Fin 4 → Bool) : K :=
  ∑ p : Fin 4, if xor (a p) (b p) then
    (-1 : K) ^ (∑ i : Fin 4, if i < p ∧ xor (a i) (b i) = true then 1 else 0) *
      f (xor (a 0) (decide (0 = p))) (xor (a 1) (decide (1 = p))) (xor (a 2) (decide (2 = p)))
        (xor (a 3) (decide (3 = p))) *
      f (xor (b 0) (decide (0 = p))) (xor (b 1) (decide (1 = p))) (xor (b 2) (decide (2 = p)))
        (xor (b 3) (decide (3 = p)))
  else 0

theorem decide_mem_symmDiff_singleton (A : Finset (Fin 4)) (i p : Fin 4) :
    decide (i ∈ A ∆ {p}) = xor (decide (i ∈ A)) (decide (i = p)) := by
  by_cases h1 : i ∈ A <;> by_cases h2 : i = p <;> simp [Finset.mem_symmDiff, h1, h2]

theorem mgExpr_eq (f : Bool → Bool → Bool → Bool → K) (A B : Finset (Fin 4)) :
    (∑ port ∈ A ∆ B, (-1 : K) ^ ((A ∆ B).filter (· < port)).card *
        subsetsOfFour f (A ∆ {port}) * subsetsOfFour f (B ∆ {port})) =
      mgE f (fun i => decide (i ∈ A)) (fun i => decide (i ∈ B)) := by
  unfold mgE
  rw [← Finset.sum_filter]
  have hs : (Finset.univ.filter fun p : Fin 4 =>
      xor (decide (p ∈ A)) (decide (p ∈ B)) = true) = A ∆ B := by
    ext p
    by_cases h1 : p ∈ A <;> by_cases h2 : p ∈ B <;> simp [Finset.mem_symmDiff, h1, h2]
  rw [hs]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hc : ((A ∆ B).filter (· < p)).card = ∑ i : Fin 4,
      if i < p ∧ xor (decide (i ∈ A)) (decide (i ∈ B)) = true then 1 else 0 := by
    rw [Finset.card_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext i
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [Finset.mem_symmDiff, h1, h2]
  rw [hc]
  simp only [subsetsOfFour, decide_mem_symmDiff_singleton]

set_option maxHeartbeats 4000000 in
theorem mgE_eq_zero {f : Bool → Bool → Bool → Bool → K} (hf : IsFourMatchgate f)
    (a b : Fin 4 → Bool) : mgE f a b = 0 := by
  obtain ⟨hpar, heven, hodd⟩ := hf
  have ha : a = ![a 0, a 1, a 2, a 3] := by
    funext i; fin_cases i <;> rfl
  have hb : b = ![b 0, b 1, b 2, b 3] := by
    funext i; fin_cases i <;> rfl
  rw [ha, hb]
  generalize a 0 = a0, a 1 = a1, a 2 = a2, a 3 = a3, b 0 = b0, b 1 = b1, b 2 = b2, b 3 = b3
  rcases hpar with hp | hp <;>
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases b0 <;> cases b1 <;> cases b2 <;>
    cases b3 <;>
    simp (config := { decide := true }) only [mgE, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Bool.xor_true,
      Bool.xor_false, Bool.not_true, Bool.not_false, decide_true, decide_false, Fin.isValue,
      ite_true, ite_false, and_true, and_false, true_and, false_and,
      hp, mul_zero, zero_mul, add_zero, zero_add, pow_zero, pow_one,
      Fin.reduceLT, Nat.reduceAdd, Matrix.head_cons, Matrix.tail_cons] <;>
    first
    | ring1
    | linear_combination heven
    | linear_combination -heven
    | linear_combination hodd
    | linear_combination -hodd

/-- **The four-leg identities give all matchgate identities.** -/
theorem caiFuMatchgateIdentities_of_isFourMatchgate {f : Bool → Bool → Bool → Bool → K}
    (hf : IsFourMatchgate f) : CaiFuMatchgateIdentities (subsetsOfFour f) := by
  intro A B
  rw [mgExpr_eq]
  exact mgE_eq_zero hf _ _

end SymPlGH.Paper.FourLegMatchgate
