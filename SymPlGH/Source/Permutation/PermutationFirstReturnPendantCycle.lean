module

public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbeddingComposition
public import SymPlGH.Source.Permutation.PermutationFirstReturnExistence

/-!
# Unmarked detours do not change contour order

Joining a disjoint unmarked cycle at a pair of flags makes the
successor at the attachment run once around that cycle. It exits
at precisely the old successor of the attachment.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {A B : Type*} [Finite A] [DecidableEq A]
variable {p : Perm A} {returned : Perm B} {origin : B → A} {a b : A}

private theorem swap_cycle_trajectory (separate : ¬p.SameCycle a b) :
    ∃ period : ℕ, 0 < period ∧ (p ^ period) b = b ∧
      (∀ n : ℕ, 0 < n → n < period → (p ^ n) b ≠ b) ∧
      ∀ n : ℕ, 0 < n → n ≤ period → ((p * swap a b) ^ n) a = (p ^ n) b := by
  classical
  let _ := Fintype.ofFinite A
  let joined := p * swap a b
  have repeatB : ∃ n : ℕ, 0 < n ∧ (p ^ n) b = b :=
    ⟨orderOf p, orderOf_pos p, by rw [pow_orderOf_eq_one,Equiv.Perm.one_apply]⟩
  let period := Nat.find repeatB
  obtain ⟨positive,returns⟩ := Nat.find_spec repeatB
  have early (n : ℕ) (pos : 0 < n) (before : n < period) : (p ^ n) b ≠ b := by
    intro repeats
    have least := Nat.find_min' repeatB ⟨pos,repeats⟩
    change period ≤ n at least
    omega
  have on_cycle (n : ℕ) : p.SameCycle b ((p ^ n) b) :=
    sameCycle_pow_right.mpr (SameCycle.refl _ _)
  have trajectory (n : ℕ) (pos : 0 < n) (before : n ≤ period) :
      (joined ^ n) a = (p ^ n) b := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases first : n = 0
      · subst n
        simp [joined]
      · have noA : (p ^ n) b ≠ a := by
          intro same
          exact separate ((same ▸ on_cycle n).symm)
        have noB := early n (Nat.pos_of_ne_zero first) (by omega)
        rw [pow_succ',Equiv.Perm.mul_apply,ih (Nat.pos_of_ne_zero first) (by omega)]
        change p (swap a b ((p ^ n) b)) = (p ^ n.succ) b
        rw [swap_apply_of_ne_of_ne noA noB,pow_succ',Equiv.Perm.mul_apply]
  exact ⟨period,positive,returns,early,trajectory⟩

/-- Crossing from one cycle to the other visits every other
flag of that cycle before it can leave by the paired flag. -/
theorem rightSwap_visits_before_mate (separate : ¬p.SameCycle a b)
    {mark : A} (marked : p.SameCycle b mark) (notMate : mark ≠ b) :
    ∃ k : ℕ, 0 < k ∧ ((p * swap a b) ^ k) a = mark ∧
      ∀ n : ℕ, 0 < n → n ≤ k → ((p * swap a b) ^ n) a ≠ b := by
  obtain ⟨period,positive,returns,early,trajectory⟩ := swap_cycle_trajectory separate
  obtain ⟨count,atMark⟩ := marked.exists_nat_pow_eq
  let step := count % period
  have within : step < period := Nat.mod_lt count positive
  have loops (repeatCount : ℕ) : ((p ^ period) ^ repeatCount) b = b := by
    induction repeatCount with
    | zero => simp
    | succ repeatCount prior => rw [pow_succ',Equiv.Perm.mul_apply,prior,returns]
  have endpoint : (p ^ step) b = mark := by
    calc
      (p ^ step) b = (p ^ step) (((p ^ period) ^ (count / period)) b) := by rw [loops]
      _ = (p ^ count) b := by rw [← pow_mul,← Equiv.Perm.mul_apply,← pow_add,Nat.mod_add_div]
      _ = mark := atMark
  have stepPositive : 0 < step := by
    by_contra! zero
    have eqZero : step = 0 := by omega
    exact notMate (by simpa only [eqZero,pow_zero,Equiv.Perm.one_apply] using endpoint.symm)
  refine ⟨step,stepPositive,(trajectory step stepPositive within.le).trans endpoint,?_⟩
  intro n pos before
  rw [trajectory n pos (before.trans within.le)]
  exact early n pos (before.trans_lt within)

private theorem firstReturn_off_swapped_cycle (separate : ¬p.SameCycle a b) :
    let fixed (x : A) := ¬p.SameCycle b x
    let restriction := p.subtypePerm (p := fixed) (fun x => not_congr (sameCycle_apply_right (y := x)))
    FirstReturnOnEmbedding (p * swap a b) restriction (Subtype.val : Subtype fixed → A) := by
  let joined := p * swap a b
  obtain ⟨period,positive,returns,_,trajectory⟩ := swap_cycle_trajectory separate
  have on_cycle (n : ℕ) : p.SameCycle b ((p ^ n) b) :=
    sameCycle_pow_right.mpr (SameCycle.refl _ _)
  dsimp only
  intro x
  change ∃ length : ℕ, 0 < length ∧ (joined ^ length) x.val = p x.val ∧
    ∀ step : ℕ, 0 < step → step < length →
      ∀ other : {z // ¬p.SameCycle b z}, (joined ^ step) x.val ≠ other.val
  by_cases passes : x.val = a
  · refine ⟨period + 1, Nat.succ_pos _, ?_,?_⟩
    · rw [passes,pow_succ',Equiv.Perm.mul_apply,trajectory period positive le_rfl,returns]
      exact congrArg p (swap_apply_right a b)
    · intro step pos early other equal
      rw [passes,trajectory step pos (by omega)] at equal
      exact other.prop (equal ▸ on_cycle step)
  · have offB : x.val ≠ b := fun same => x.prop (same.symm ▸ SameCycle.refl _ b)
    refine ⟨1,Nat.zero_lt_one,?_,fun _ pos early => by omega⟩
    rw [pow_one]
    exact congrArg p (swap_apply_of_ne_of_ne passes offB)

/-- An attached cycle with no marked flag is just an unmarked detour. -/
theorem FirstReturnOnEmbedding.mul_swap_unmarked_cycle
    (before : FirstReturnOnEmbedding p returned origin)
    (separate : ¬p.SameCycle a b) (unmarked : ∀ d, ¬p.SameCycle b (origin d)) :
    FirstReturnOnEmbedding (p * swap a b) returned origin := by
  let restricted := p.subtypePerm (p := fun x => ¬p.SameCycle b x) (fun _ => not_congr sameCycle_apply_right)
  let retained (d : B) : {x // ¬p.SameCycle b x} := ⟨origin d,unmarked d⟩
  have power (n : ℕ) (x : {x // ¬p.SameCycle b x}) : ((restricted ^ n) x).val = (p ^ n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply]
      change p (((restricted ^ n) x).val) = _
      rw [ih]
  have read : FirstReturnOnEmbedding restricted returned retained := by
    intro d
    obtain ⟨length,positive,finish,skip⟩ := before d
    refine ⟨length,positive,Subtype.ext (by rw [power]; exact finish),?_⟩
    intro n positiveN earlier other equal
    have same := congrArg Subtype.val equal
    rw [power] at same
    exact skip n positiveN earlier other same
  exact FirstReturnOnEmbedding.trans _ restricted returned Subtype.val retained Subtype.val_injective
    (firstReturn_off_swapped_cycle separate) read

/-- An unmarked detour can be contracted or pruned without changing
the return on the same literal marked flags. -/
theorem firstReturnOnEmbedding_mul_swap_unmarked_cycle_iff [Finite B]
    (injective : Function.Injective origin)
    (separate : ¬p.SameCycle a b) (unmarked : ∀ d, ¬p.SameCycle b (origin d)) :
    FirstReturnOnEmbedding (p * swap a b) returned origin ↔
      FirstReturnOnEmbedding p returned origin := by
  constructor
  · intro after
    obtain ⟨beforeReturn,before⟩ := exists_firstReturnOnEmbedding p origin injective
    have same := (before.mul_swap_unmarked_cycle separate unmarked).unique after injective
    rwa [same] at before
  · intro before
    exact before.mul_swap_unmarked_cycle separate unmarked

end SymPlGH.Source.Permutation
