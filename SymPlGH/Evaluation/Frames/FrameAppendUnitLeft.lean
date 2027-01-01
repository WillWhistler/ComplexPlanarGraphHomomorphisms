module

public import SymPlGH.Evaluation.Frames.FrameAppendConst

/-!
# Right multiplication by elements constant on the first slots (Lemma 13.19)

See Lemma 13.19 (the opened points at new wires).

For sorts `s` followed by sorts `t` (`appendSort t s`):

* `sum_headCross_unit`: the head crossing summed over its second label is the identity on the tuples (the unit flips);
* `sum_frameMul_tupJoin_unitLeft`: **summing the frame product over the labels of the right factor at the slots of
  `s`** gives the identity on the slots of `s` beside the frame product on the slots of `t`;
* `rightMulM_tailVec`: the right multiplication by an element depending only on the labels at the slots of `t` is the
  identity on the slots of `s` beside the right multiplication of the frame on the slots of `t`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The head crossing summed over its second label** is the identity on the tuples (the unit flips). -/
theorem sum_headCross_unit {N : ℕ} (sort : Fin (N + 1) → σ) (a c : F.Tup (fun i : Fin N => sort i.succ))
    (p : F.X (sort 0)) : ∑ y₀, F.headCross sort a c p y₀ = if a = c then 1 else 0 := by
  have h := cableBlocks_unitFlip (fun i : Fin N => F.cross (sort i.succ) (sort 0)) (fun i => F.unitFlip _ _) a c
  have h1 := congrFun h p
  by_cases hac : a = c
  · simpa [Matrix.mulVec, dotProduct, hac, headCross] using h1
  · simpa [Matrix.mulVec, dotProduct, hac, headCross] using h1

/-- **Summing the frame product over the labels of the right factor at the slots of `s`** gives the identity on the
slots of `s` beside the frame product on the slots of `t`. -/
theorem sum_frameMul_tupJoin_unitLeft {P : ℕ} (t : Fin P → σ) :
    ∀ {N : ℕ} (s : Fin N → σ) (z x : F.Tup s) (zt xt yt : F.Tup t),
      ∑ y : F.Tup s, F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s x xt, F.tupJoin t s y yt) =
        (if z = x then 1 else 0) * F.frameMul t zt (xt, yt)
  | 0, s, z, x, zt, xt, yt => by
    have hz : z = x := funext fun i => i.elim0
    simp only [hz, ↓reduceIte, one_mul]
    rw [Fintype.sum_eq_single z (fun y hy => absurd (funext fun i => i.elim0) hy)]
    rfl
  | N + 1, s, z, x, zt, xt, yt => by
    classical
    have ih := sum_frameMul_tupJoin_unitLeft t (Fin.tail s) (Fin.tail z) (Fin.tail x) zt xt yt
    rw [F.sum_tup_succ s]
    by_cases h0 : x 0 = z 0
    · have step : ∀ (y₀ : F.X (s 0)) (y' : F.Tup (fun i : Fin N => s i.succ)),
          F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s x xt, F.tupJoin t s (Fin.cons y₀ y') yt) =
            ∑ a : F.Tup (fun i : Fin (P + N) => appendSort t s i.succ),
              F.headCross (N := P + N) (appendSort t s) a (Fin.tail (F.tupJoin t s x xt)) (z 0) y₀ *
              F.frameMul (fun i : Fin (P + N) => appendSort t s i.succ) (Fin.tail (F.tupJoin t s z zt))
                (a, Fin.tail (F.tupJoin t s (Fin.cons y₀ y') yt)) := by
        intro y₀ y'
        rw [F.frameMul_succ (N := P + N) (appendSort t s)]
        exact ite_eq_left_of_eq_true _ _ (eq_true h0)
      simp only [step]
      refine (sum_sum_sum_mul (fun a y₀ => F.headCross (N := P + N) (appendSort t s) a (Fin.tail (F.tupJoin t s x xt))
          (z 0) y₀)
        (fun a (y' : F.Tup (fun i : Fin N => s i.succ)) => F.frameMul (fun i : Fin (P + N) => appendSort t s i.succ)
          (Fin.tail (F.tupJoin t s z zt)) (a, F.tupJoin t (Fin.tail s) y' yt))).trans ?_
      refine (Finset.sum_congr rfl fun a _ => congrArg (· * _)
        (F.sum_headCross_unit (N := P + N) (appendSort t s) a (Fin.tail (F.tupJoin t s x xt)) (z 0))).trans ?_
      refine (Fintype.sum_eq_single (Fin.tail (F.tupJoin t s x xt)) (fun a ha => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false ha), zero_mul])).trans ?_
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
      refine ih.trans ?_
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((F.tup_eq_iff s z x).mpr ⟨h0.symm, h1⟩) h2
      · exact absurd (h2 ▸ rfl) h1
      · rfl
    · have hzx : ¬ z = x := fun h => h0 (h ▸ rfl)
      have step : ∀ (y₀ : F.X (s 0)) (y' : F.Tup (fun i : Fin N => s i.succ)),
          F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s x xt, F.tupJoin t s (Fin.cons y₀ y') yt) =
            0 := by
        intro y₀ y'
        rw [F.frameMul_succ (N := P + N) (appendSort t s)]
        exact ite_eq_right_of_eq_false _ _ (eq_false h0)
      simp only [step, Finset.sum_const_zero]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hzx), zero_mul]

/-- **The right multiplication by an element depending only on the labels at the slots of `t`** is the identity on
the slots of `s` beside the right multiplication of the frame on the slots of `t`. -/
theorem rightMulM_tailVec {P : ℕ} (t : Fin P → σ) {N : ℕ} (s : Fin N → σ) (v : F.Tup t → ℂ)
    (z x : F.Tup s) (zt xt : F.Tup t) :
    rightMulM (F.frameMul (appendSort t s)) (fun w => v (F.tupSplit t s w).2) (F.tupJoin t s z zt)
        (F.tupJoin t s x xt) = (if z = x then 1 else 0) * rightMulM (F.frameMul t) v zt xt := by
  simp only [rightMulM, of_apply]
  rw [F.sum_tupJoin t s]
  simp only [F.tupSplit_tupJoin]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, F.sum_frameMul_tupJoin_unitLeft t s z x zt xt b, mul_assoc]

end SymPlGH.Evaluation.Frames.CodeFamily
