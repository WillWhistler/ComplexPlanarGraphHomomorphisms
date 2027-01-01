module

public import SymPlGH.Evaluation.Frames.SlotLetterPassage

/-!
# The physical passage of a reference with merged lines through a carrier is unitary

See Lemma 13.19 (the passages are unitary, and crossings extend to words by cabling).

* `pointPass_rows`: the passages of a code line through a carrier have orthonormal rows (the passage of
  each code is unitary; points of distinct codes do not pass into one another).
* `letterCable_sorts`: the lines keep the codes of their points while passing.
* `letterCable_rows`: the cable of the lines and of the frame through a letter has orthonormal rows.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- A nonzero point passage preserves the sort of the point. -/
theorem pointPass_ne_zero {y' : Y} {c' c : F.Pt} {y : Y} (h : pointPass P y' c' c y ≠ 0) : c'.1 = c.1 := by
  by_contra hc
  exact h (by simp [pointPass, hc])

/-- **The passages of a code line through a carrier have orthonormal rows.** -/
theorem pointPass_rows (y₁ y₂ : Y) (c' c'' : F.Pt) :
    ∑ c, ∑ y, pointPass P y₁ c' c y * star (pointPass P y₂ c'' c y) = if y₁ = y₂ ∧ c' = c'' then 1 else 0 := by
  obtain ⟨s', x₁⟩ := c'
  obtain ⟨s'', x₂⟩ := c''
  rw [Fintype.sum_sigma, Finset.sum_eq_single s' (fun s _ hs => Finset.sum_eq_zero fun x _ =>
      Finset.sum_eq_zero fun y _ => by simp [pointPass, Ne.symm hs]) (by simp)]
  by_cases hs : s'' = s'
  · subst hs
    have hu := congrFun (congrFun (P.unitary s'').2 (y₁, x₁)) (y₂, x₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq] at hu
    simp only [pointPass, dite_true, cast_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [hu]
  · have hne : ¬ (y₁ = y₂ ∧ (⟨s', x₁⟩ : F.Pt) = ⟨s'', x₂⟩) := fun h => hs (congrArg Sigma.fst h.2).symm
    rw [ite_eq_right hne]
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      simp [pointPass, hs]

/-- **The lines keep the codes of their points while passing.** -/
theorem letterCable_sorts : ∀ {p : ℕ} {y' : Y} {t' : F.Tup sort} {x' : Fin p → F.Pt} {t : F.Tup sort}
    {x : Fin p → F.Pt} {y : Y}, letterCable sort P p y' t' x' t x y ≠ 0 → ∀ l, (x' l).1 = (x l).1
  | 0, _, _, _, _, _, _, _, l => l.elim0
  | p + 1, y', t', x', t, x, y, h, l => by
    obtain ⟨y₁, -, hy₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h₁ := left_ne_zero_of_mul hy₁
    have h₂ := right_ne_zero_of_mul hy₁
    refine Fin.lastCases ?_ (fun i => ?_) l
    · exact pointPass_ne_zero P h₁
    · exact letterCable_sorts h₂ i

/-- **The cable of the lines and of the frame through a letter has orthonormal rows.** -/
theorem letterCable_rows : ∀ {p : ℕ} (y' y'' : Y) (t' t'' : F.Tup sort) (x' x'' : Fin p → F.Pt),
    ∑ t, ∑ x, ∑ y, letterCable sort P p y' t' x' t x y * star (letterCable sort P p y'' t'' x'' t x y) =
      if y' = y'' ∧ t' = t'' ∧ x' = x'' then 1 else 0
  | 0, y', y'', t', t'', x', x'' => by
    have hu := congrFun (congrFun (cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))).1
      (y', t')) (y'', t'')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq] at hu
    have hx : x' = x'' := funext fun i => i.elim0
    simp only [letterCable, Fintype.sum_unique, hx, and_true]
    exact hu
  | p + 1, y', y'', t', t'', x', x'' => by
    have hi : ∀ (c : F.Pt) (w : Fin p → F.Pt), Fin.init ((Fin.snocEquiv fun _ => F.Pt) (c, w)) = w :=
      fun c w => by funext i; simp [Fin.snocEquiv, Fin.init]
    have split : ∑ t, ∑ x, ∑ y, letterCable sort P (p + 1) y' t' x' t x y *
          star (letterCable sort P (p + 1) y'' t'' x'' t x y) =
        ∑ y₁, ∑ y₂, (∑ t, ∑ x₀, letterCable sort P p y' t' (Fin.init x') t x₀ y₁ *
            star (letterCable sort P p y'' t'' (Fin.init x'') t x₀ y₂)) *
          (∑ c, ∑ y, pointPass P y₁ (x' (Fin.last p)) c y * star (pointPass P y₂ (x'' (Fin.last p)) c y)) := by
      have e : ∀ t, ∑ x, ∑ y, letterCable sort P (p + 1) y' t' x' t x y *
            star (letterCable sort P (p + 1) y'' t'' x'' t x y) =
          ∑ c, ∑ x₀, ∑ y, ∑ y₂, ∑ y₁, pointPass P y₁ (x' (Fin.last p)) c y *
            letterCable sort P p y' t' (Fin.init x') t x₀ y₁ *
            star (pointPass P y₂ (x'' (Fin.last p)) c y * letterCable sort P p y'' t'' (Fin.init x'') t x₀ y₂) := by
        intro t
        rw [← (Fin.snocEquiv (fun _ => F.Pt)).sum_comp, Fintype.sum_prod_type]
        simp only [letterCable, Fin.snocEquiv_apply, Fin.snoc_last, hi, star_sum, Finset.sum_mul, Finset.mul_sum, Fin.init_snoc]
      simp only [e, star_mul', Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv
        ⟨fun q => (q.2.2.2.2.2, (q.2.2.2.2.1, ((q.2.1, q.2.2.2.1), (q.1, q.2.2.1)))),
          fun r => (r.2.2.2.1, (r.2.2.1.1, (r.2.2.2.2, (r.2.2.1.2, (r.2.1, r.1))))),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by
            simp only [Equiv.coe_fn_mk]
            ring)
    rw [split]
    simp only [pointPass_rows, mul_ite, mul_one, mul_zero]
    have collapse : ∀ y₁ : Y, (∑ y₂, if y₁ = y₂ ∧ x' (Fin.last p) = x'' (Fin.last p) then
        ∑ t, ∑ x₀, letterCable sort P p y' t' (Fin.init x') t x₀ y₁ *
          star (letterCable sort P p y'' t'' (Fin.init x'') t x₀ y₂) else 0) =
        if x' (Fin.last p) = x'' (Fin.last p) then ∑ t, ∑ x₀, letterCable sort P p y' t' (Fin.init x') t x₀ y₁ *
          star (letterCable sort P p y'' t'' (Fin.init x'') t x₀ y₁) else 0 := fun y₁ => by
      by_cases hL : x' (Fin.last p) = x'' (Fin.last p) <;> simp [hL]
    simp only [collapse]
    by_cases hL : x' (Fin.last p) = x'' (Fin.last p)
    · simp only [hL, ite_true]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ => Finset.sum_comm,
        letterCable_rows y' y'' t' t'' (Fin.init x') (Fin.init x'')]
      have hx : (Fin.init x' = Fin.init x'') ↔ x' = x'' := by
        constructor
        · intro h
          rw [← Fin.snoc_init_self x', ← Fin.snoc_init_self x'', h, hL]
        · intro h
          rw [h]
      simp only [hx]
    · have hx : ¬ x' = x'' := fun h => hL (by rw [h])
      simp [hL, hx]

end SymPlGH.Evaluation.Frames.CodeFamily
