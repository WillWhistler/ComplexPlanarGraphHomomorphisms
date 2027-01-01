module

public import SymPlGH.Paper.Section15StepsBundlesAppend

/-!
# Section 15.11, Lemmas 15.57 and 15.59: the two crossings of two blocks of lists are inverse

For two blocks of lists of sorts `s` and `t`, the crossing of the tuples on `t` through those on `s` (`tailCross t s`,
the crossing used in the product of the list algebra `𝒪 ⊗ 𝒪'`) and the crossing of the tuples on `s` through those
on `t` are inverse to each other: `tailCross s t` is the conjugate of `tailCross t s` with inputs and outputs exchanged
(the passages of the codes are inverse to the opposite passages, `CodeFamily.opposite`). As passages of the list
wires through the tuples (`tupCarrier`): the passage of the list wire `t` through the tuples on `s` is the inverse of
the passage of the list wire `s` through the tuples on `t`.

* `sum_tup_single`, `tup_single_eq_iff`: tuples on one slot;
* `tailCross_nil_left`, `tailCross_left`, `tailCross_single_left`: the crossing of a tuple with no code, the crossing
  of a tuple code by code from the left, and the crossing of a single code;
* `tailCross_star`: the symmetry;
* `framePassage_tupCarrier_symm`: `P_{t, 𝒪_s} = (P_{s, 𝒪_t})^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Symmetry

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- Tuples on one slot are the labels of its code. -/
theorem sum_tup_single (c : σ) {M : Type} [AddCommMonoid M] (f : F.Tup (fun _ : Fin 1 => c) → M) :
    ∑ A, f A = ∑ a : F.X c, f (fun _ => a) := by
  let e : F.Tup (fun _ : Fin 1 => c) ≃ F.X c :=
    { toFun := fun A => A 0
      invFun := fun a _ => a
      left_inv := fun A => funext fun i => by fin_cases i; rfl
      right_inv := fun a => rfl }
  exact Fintype.sum_equiv e f (fun a => f (fun _ => a)) (fun A => congrArg f (funext fun i => by fin_cases i; rfl))

theorem tup_single_eq_iff (c : σ) (A B : F.Tup (fun _ : Fin 1 => c)) : A = B ↔ A 0 = B 0 := by
  constructor
  · rintro rfl; rfl
  · intro h; funext i; fin_cases i; exact h

theorem brd_sum4 {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (g : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ c, ∑ d, ∑ b, ∑ a, g a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ p : α × β × γ × δ, g p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ b, ∑ a, g a b c d = ∑ p : γ × δ × β × α, g p.2.2.2 p.2.2.1 p.1 p.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1)
      invFun := fun q => (q.2.2.2, q.2.2.1, q.1, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- **The crossing of a tuple with no code** is the identity. -/
theorem tailCross_nil_left (u : Fin 0 → σ) : ∀ {P : ℕ} (v : Fin P → σ) (p q : F.Tup v) (r o : F.Tup u),
    F.tailCross u v p q r o = if p = q then 1 else 0
  | 0, v, p, q, r, o => by
    have hp : p = q := funext fun i => i.elim0
    have hr : r = o := funext fun i => i.elim0
    simp [CodeFamily.tailCross, hp, hr]
  | P + 1, v, p, q, r, o => by
    have ih := tailCross_nil_left u (Fin.tail v) (Fin.tail p) (Fin.tail q) r o
    rw [F.tailCross_succ]
    have hu : ∀ A : F.Tup u, A = o := fun A => funext fun i => i.elim0
    rw [Fintype.sum_eq_single o (fun A hA => absurd (hu A) hA)]
    have hc : cableBlocks (fun j => F.cross (u j) (v 0)) o o = 1 := by simp [cableBlocks]
    rw [hc]
    erw [ih]
    by_cases h0 : p 0 = q 0 <;> by_cases ht : Fin.tail p = Fin.tail q
    · have : p = q := (F.tup_eq_iff v p q).2 ⟨h0, ht⟩
      simp [this, h0, ht, Matrix.one_apply] <;> first | rfl | exact ht
    · have : p ≠ q := fun h => ht (h ▸ rfl)
      simp [this, h0, ht, Matrix.one_apply] <;> first | rfl | exact ht
    · have : p ≠ q := fun h => h0 (h ▸ rfl)
      simp [this, h0, ht, Matrix.one_apply] <;> first | rfl | exact ht
    · have : p ≠ q := fun h => h0 (h ▸ rfl)
      simp [this, h0, ht, Matrix.one_apply] <;> first | rfl | exact ht

/-- **The crossing of a single code**: the conjugate of the cable of the passages of the crossed codes through it. -/
theorem tailCross_single_left (a : σ) : ∀ {P : ℕ} (t : Fin P → σ) (p q : F.Tup t)
    (r o : F.Tup (fun _ : Fin 1 => a)),
    F.tailCross (fun _ : Fin 1 => a) t p q r o = star (cableBlocks (fun j => F.cross (t j) a) q p (o 0) (r 0))
  | 0, t, p, q, r, o => by
    simp only [CodeFamily.tailCross]
    have hc : cableBlocks (fun j => F.cross (t j) a) q p = 1 := by simp [cableBlocks]
    rw [hc, Matrix.one_apply]
    by_cases h : r 0 = o 0
    · have : r = o := (tup_single_eq_iff F a r o).2 h
      simp [this]
    · have : r ≠ o := fun e => h (e ▸ rfl)
      simp [this, Ne.symm h]
  | P + 1, t, p, q, r, o => by
    rw [F.tailCross_succ, sum_tup_single, F.cableBlocks_head t (fun s => F.cross s a), Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have ih := tailCross_single_left a (Fin.tail t) (Fin.tail p) (Fin.tail q) r (fun _ => x)
    have h1 : cableBlocks (fun j : Fin 1 => F.cross ((fun _ : Fin 1 => a) j) (t 0)) (fun _ => x) o (p 0) (q 0) =
        F.cross a (t 0) (p 0, x) (o 0, q 0) := by
      simp [cableBlocks, passageBlock]
    erw [h1, ih, star_mul']
    congr 1
    rw [F.opposite (t 0) a]
    simp [passageBlock, conjTranspose_apply]

/-- **The crossing of a tuple code by code from the left**: the tuple without its first code crosses first, then the
first code crosses the result. -/
theorem tailCross_left {P : ℕ} (t : Fin (P + 1) → σ) : ∀ {N : ℕ} (s : Fin N → σ) (w y : F.Tup s) (zt xt : F.Tup t),
    F.tailCross t s w y zt xt = ∑ y'' : F.Tup s, F.tailCross (Fin.tail t) s y'' y (Fin.tail zt) (Fin.tail xt) *
      F.tailCross (fun _ : Fin 1 => t 0) s w y'' (fun _ => zt 0) (fun _ => xt 0)
  | 0, s, w, y, zt, xt => by
    have hu : ∀ A : F.Tup s, A = y := fun A => funext fun i => i.elim0
    rw [Fintype.sum_eq_single y (fun A hA => absurd (hu A) hA)]
    simp only [CodeFamily.tailCross]
    by_cases h0 : zt 0 = xt 0 <;> by_cases ht : Fin.tail zt = Fin.tail xt
    · have : zt = xt := (F.tup_eq_iff t zt xt).2 ⟨h0, ht⟩
      have h1 : (fun _ : Fin 1 => zt 0) = fun _ => xt 0 := by rw [h0]
      simp [this, h1] <;> rfl
    · have : zt ≠ xt := fun h => ht (h ▸ rfl)
      simp [this, ht] <;> exact fun _ => ht
    · have : zt ≠ xt := fun h => h0 (h ▸ rfl)
      have h1 : (fun _ : Fin 1 => zt 0) ≠ fun _ => xt 0 := fun h => h0 (congrFun h 0)
      simp [this, h1]
    · have : zt ≠ xt := fun h => h0 (h ▸ rfl)
      have h1 : (fun _ : Fin 1 => zt 0) ≠ fun _ => xt 0 := fun h => h0 (congrFun h 0)
      simp [this, h1]
  | N + 1, s, w, y, zt, xt => by
    have ih := tailCross_left t (Fin.tail s)
    have L : F.tailCross t s w y zt xt = ∑ a : F.X (t 0), ∑ A' : F.Tup (Fin.tail t), ∑ m : F.X (s 0),
        ∑ y3 : F.Tup (Fin.tail s), passageBlock (F.cross (t 0) (s 0)) a (xt 0) (w 0) m *
          cableBlocks (fun j : Fin P => F.cross (t j.succ) (s 0)) A' (Fin.tail xt) m (y 0) *
          F.tailCross (Fin.tail t) (Fin.tail s) y3 (Fin.tail y) (Fin.tail zt) A' *
          F.tailCross (fun _ : Fin 1 => t 0) (Fin.tail s) (Fin.tail w) y3 (fun _ => zt 0) (fun _ => a) := by
      rw [F.tailCross_succ t s w y zt xt, F.sum_tup_succ t]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun A' _ => ?_
      rw [F.cableBlocks_head t (fun r => F.cross r (s 0)), Matrix.mul_apply,
        ih (Fin.tail w) (Fin.tail y) zt (Fin.cons a A'), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y3 _ => ?_
      simp only [Fin.cons_zero, Fin.tail_cons]
      ring
    have R : (∑ y'' : F.Tup s, F.tailCross (Fin.tail t) s y'' y (Fin.tail zt) (Fin.tail xt) *
        F.tailCross (fun _ : Fin 1 => t 0) s w y'' (fun _ => zt 0) (fun _ => xt 0)) =
        ∑ m : F.X (s 0), ∑ y3 : F.Tup (Fin.tail s), ∑ A' : F.Tup (Fin.tail t), ∑ a : F.X (t 0),
          passageBlock (F.cross (t 0) (s 0)) a (xt 0) (w 0) m *
          cableBlocks (fun j : Fin P => F.cross (Fin.tail t j) (s 0)) A' (Fin.tail xt) m (y 0) *
          F.tailCross (Fin.tail t) (Fin.tail s) y3 (Fin.tail y) (Fin.tail zt) A' *
          F.tailCross (fun _ : Fin 1 => t 0) (Fin.tail s) (Fin.tail w) y3 (fun _ => zt 0) (fun _ => a) := by
      rw [F.sum_tup_succ s]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y3 _ => ?_
      erw [F.tailCross_succ (Fin.tail t) s, F.tailCross_succ (fun _ : Fin 1 => t 0) s]
      rw [sum_tup_single, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun a _ => ?_
      have h1 : cableBlocks (fun j : Fin 1 => F.cross ((fun _ : Fin 1 => t 0) j) (s 0)) (fun _ => a)
          (fun _ => xt 0) (w 0) m = passageBlock (F.cross (t 0) (s 0)) a (xt 0) (w 0) m := by
        simp [cableBlocks]
      simp only [Fin.cons_zero, Fin.tail_cons]
      erw [h1]
      ring
    rw [L, R, brd_sum4]
    rfl

/-- **The two crossings of two tuples are inverse**: the crossing of the tuples on `s` through those on `t` is the
conjugate of the crossing of the tuples on `t` through those on `s`, inputs and outputs exchanged. -/
theorem tailCross_star : ∀ {N : ℕ} (s : Fin N → σ) {P : ℕ} (t : Fin P → σ) (w y : F.Tup s) (zt xt : F.Tup t),
    star (F.tailCross t s w y zt xt) = F.tailCross s t xt zt y w
  | 0, s, P, t, w, y, zt, xt => by
    rw [tailCross_nil_left]
    simp only [CodeFamily.tailCross]
    by_cases h : zt = xt
    · simp [h]
    · simp [h, Ne.symm h]
  | N + 1, s, P, t, w, y, zt, xt => by
    rw [F.tailCross_succ t s w y zt xt, star_sum, tailCross_left F s t xt zt y w]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [star_mul', tailCross_star (Fin.tail s) t (Fin.tail w) (Fin.tail y) zt A,
      tailCross_single_left F (s 0) t xt A (fun _ => y 0) (fun _ => w 0)]
    exact mul_comm _ _

end Symmetry

section Passages

variable (F : CodeFamily Bool)

/-- **The passage of the list wire `t` through the tuples on `s` is the inverse of the passage of the list wire `s`
through the tuples on `t`.** -/
theorem framePassage_tupCarrier_symm {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool) :
    F.framePassage (SymPlGH.Paper.Section15.tupCarrier F s) t =
      (F.framePassage (SymPlGH.Paper.Section15.tupCarrier F t) s)ᴴ := by
  ext ⟨y, o⟩ ⟨i, z⟩
  rw [conjTranspose_apply]
  have h1 := F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s z y i o
  have h2 := F.star_cableBlocks_of_cross (longTailCarrier F s) s (Equiv.refl _) (longTailCarrier_cross F s) t o i y z
  simp only [Equiv.refl_apply] at h1 h2
  change cableBlocks (fun j => (longTailCarrier F s).pass (t j)) o i y z =
    star (cableBlocks (fun j => (longTailCarrier F t).pass (s j)) z y i o)
  rw [h1, ← star_star (cableBlocks (fun j => (longTailCarrier F s).pass (t j)) o i y z), h2, tailCross_star]

end Passages

end SymPlGH.Paper.Section15Steps
