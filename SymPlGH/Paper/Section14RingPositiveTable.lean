module

public import SymPlGH.Evaluation.Odd.Record.KernelOneValue
public import SymPlGH.Evaluation.Ordinary.Record.FamilyRatio

/-!
# The ring of four discs: the table of the statement (Lemma 14.55)

Two generic facts about a closed family of tables of finite type, used in the proof of Lemma 14.55.

* `positive_table_on_image` (the last part of the proof of Lemma 14.55, "Nonnegative entries"): a table `f` that is
  zero or a scaled member, and whose values are nonnegative on a set `S` of tuples, agrees on `S` with a table `g`
  that is zero or a scaled member and has nonnegative values everywhere. The table `g` is `c` times the indicator of
  the support of `f`: the nonzero entries of `f` differ by roots of unity (Lemma 12.1(a)); those on `S` are positive,
  hence equal to one number `c`.
* `sum_update_mem`, `marginal_single_fibre`: summing a member over the labels at a set `J` of positions, kept as
  positions, gives a member; when every tuple that agrees with `t` off `J` and has a nonzero entry is the tuple `a`,
  the sum at `t` is the entry at `a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsRing

open SymPlGH.Problem.CaiChen SymPlGH.Statement SymPlGH.Core SymPlGH.FiniteType
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped ComplexOrder

/-- **The table of the statement of Lemma 14.55** ("Nonnegative entries"): a table `f` that is zero or a scaled member
of a closed family with finitely many rays at the square arity, with nonnegative values on a set `S`, agrees on `S`
with a table that is zero or a scaled member and has nonnegative values everywhere. -/
theorem positive_table_on_image {d n : ℕ} {P : Presentation d}
    (F : ClosedRecordFamily P)
    (finite : (projectiveRay P.K '' F.functions (d * d)).Finite)
    (ι : P.K →+* ℂ) {f : (Fin n → Fin d) → P.K}
    (hm : f = 0 ∨ f ∈ F.scaled.functions n)
    (S : (Fin n → Fin d) → Prop) (hn : ∀ x, S x → 0 ≤ ι (f x)) :
    ∃ g : (Fin n → Fin d) → P.K, (g = 0 ∨ g ∈ F.scaled.functions n) ∧
      (∀ x, 0 ≤ ι (g x)) ∧ ∀ x, S x → g x = f x := by
  classical
  by_cases hex : ∃ a, S a ∧ f a ≠ 0
  · obtain ⟨a, ha, hfa⟩ := hex
    have hf : f ∈ F.scaled.functions n := hm.resolve_left (fun e => hfa (congrFun e a))
    have hk : ∀ x, ∃ k : ℕ, 0 < k ∧ (f x ≠ 0 → (f x / f a) ^ k = 1) := by
      intro x
      by_cases hx : f x = 0
      · exact ⟨1, Nat.zero_lt_one, fun h => (h hx).elim⟩
      obtain ⟨k, hkp, e⟩ := ratio_pow_eq_one_scaled F finite hf hx hfa
      exact ⟨k, hkp, fun _ => e⟩
    choose k hpos he using hk
    let N := ∏ x, k x
    have hN : 0 < N := Finset.prod_pos (fun x _ => hpos x)
    have hpow : ∀ x, f x ≠ 0 → f x ^ N = f a ^ N := by
      intro x hx
      apply (div_eq_one_iff_eq (pow_ne_zero N hfa)).mp
      rw [← div_pow]
      obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ x)
      change (f x / f a) ^ (∏ t, k t) = 1
      rw [hb, pow_mul, he x hx, one_pow]
    let c := f a / f a ^ N
    have hc : c ≠ 0 := div_ne_zero hfa (pow_ne_zero N hfa)
    have hmem : (fun x => f x ^ N) ∈ F.scaled.functions n := by
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [hl]
      exact pow_mem F.scaled hf l
    let g := c • (fun x => f x ^ N)
    have hg : g ∈ F.scaled.functions n := by
      obtain ⟨b, hb, u, hu, heq⟩ := hmem
      refine ⟨c * b, mul_ne_zero hc hb, u, hu, ?_⟩
      change c • (fun x => f x ^ N) = (c * b) • u
      rw [heq, smul_smul]
    have heval (x : Fin n → Fin d) : g x = if f x = 0 then 0 else f a := by
      change c * f x ^ N = _
      split_ifs with hx
      · rw [hx, zero_pow hN.ne', mul_zero]
      · rw [hpow x hx]
        exact div_mul_cancel₀ _ (pow_ne_zero N hfa)
    refine ⟨g, Or.inr hg, ?_, ?_⟩
    · intro x
      rw [heval]
      split_ifs
      · simp
      · exact hn a ha
    · intro x hx
      rw [heval]
      split_ifs with h
      · exact h.symm
      · exact (eq_of_ratio_pow_nonneg ι h hfa (hn x hx) (hn a ha) (hpos x) (he x h)).symm
  · refine ⟨0, Or.inl rfl, fun x => by simp, ?_⟩
    intro x hx
    change (0 : P.K) = f x
    symm
    by_contra h
    exact hex ⟨x, hx, h⟩

/-- **Summing a member over the label at one position, kept as a position, gives a member.** -/
theorem sum_update_mem {d n : ℕ} {P : Presentation d} (F : ClosedRecordFamily P)
    {g : (Fin n → Fin d) → P.K} (hg : g ∈ F.functions n) (i : Fin n) :
    (fun t => ∑ c : Fin d, g (Function.update t i c)) ∈ F.functions n := by
  let p : Fin n → Fin (n + 1) := fun j => if j = i then Fin.last n else j.castSucc
  have h := F.sumLast (F.reindex hg p)
  have he : ∀ (t : Fin n → Fin d) (c : Fin d),
      (Fin.snoc t c : Fin (n + 1) → Fin d) ∘ p = Function.update t i c := by
    intro t c
    funext j
    by_cases hj : j = i
    · subst j
      simp [Function.comp_apply, p, Fin.snoc_last]
    · simp [Function.comp_apply, p, hj, Fin.snoc_castSucc, Function.update_of_ne]
  simpa only [he] using h

open scoped Classical in
/-- **The marginal over a set `J` of positions at a single fibre**: summing a member over the labels at `J`, kept as
positions, gives a member `g`; at a tuple `t` such that every tuple agreeing with `t` off `J` with a nonzero entry is
`a`, the value of `g` is the entry at `a` if `a` agrees with `t` off `J`, and zero otherwise. -/
theorem marginal_single_fibre {d n : ℕ} {P : Presentation d} (F : ClosedRecordFamily P)
    {f : (Fin n → Fin d) → P.K} (hf : f ∈ F.functions n) (J : Finset (Fin n)) :
    ∃ g ∈ F.functions n, ∀ a t : Fin n → Fin d,
      (∀ u, (∀ j, j ∉ J → u j = t j) → u ≠ a → f u = 0) →
      g t = if (∀ j, j ∉ J → a j = t j) then f a else 0 := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨f, hf, ?_⟩
    intro a t ht
    split_ifs with h
    · have e : a = t := funext fun j => h j (by simp)
      rw [e]
    · exact ht t (fun _ _ => rfl) (fun e => h (fun j _ => congrFun e.symm j))
  | @insert i S hi ih =>
    obtain ⟨g, hg, eg⟩ := ih
    refine ⟨_, sum_update_mem F hg i, ?_⟩
    intro a t ht
    have hstep (c : Fin d) := eg a (Function.update t i c) (by
      intro u hu
      apply ht u
      intro j hj
      have hji : j ≠ i := by intro e; subst j; exact hj (by simp)
      exact (hu j (fun h => hj (Finset.mem_insert_of_mem h))).trans
        (Function.update_of_ne hji _ _))
    change (∑ c : Fin d, g (Function.update t i c)) = _
    rw [Finset.sum_eq_single (a i)]
    · rw [hstep]
      have he : (∀ j, j ∉ S → a j = Function.update t i (a i) j) ↔
          (∀ j, j ∉ insert i S → a j = t j) := by
        constructor
        · intro h j hj
          simp only [Finset.mem_insert, not_or] at hj
          rw [h j hj.2, Function.update_of_ne hj.1]
        · intro h j hj
          by_cases e : j = i
          · subst j; simp
          · rw [Function.update_of_ne e]
            exact h j (by simp [e, hj])
      simp only [he]
    · intro c _ hc
      rw [hstep, if_neg]
      intro h
      exact hc (by simpa using (h i hi).symm)
    · simp

end SymPlGH.Paper.StepsRing
