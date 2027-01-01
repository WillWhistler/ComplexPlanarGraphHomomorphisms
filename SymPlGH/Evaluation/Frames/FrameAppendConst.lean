module

public import SymPlGH.Evaluation.Frames.Frame
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader

/-!
# Elements of the frame constant on appended slots multiply like their restrictions (Lemma 13.19 and Section 15)

See Lemma 13.19 (the full frame `A` takes `n_s` slots of each sort. It multiplies slotwise, using the
symmetries to interleave the factors) and Section 15 (`A` is presented by all the old slots, one old pair for
every factor that is a bundle).

For sorts `s` followed by sorts `t` (`appendSort t s`, the tuples `tupJoin`):

* `cableBlocks_appendSort`: the cable through the appended slots is the cable through the slots of `s` followed by
  the cable through the slots of `t`;
* `sum_frameMul_tupJoin`: summing the frame product over the labels of the left factor at the appended slots gives the
  frame product on the slots of `s`, beside the identity on the appended slots;
* `leftMulM_appendedConst`: the left multiplication of the frame on all the slots by an element constant on the appended
  slots is the left multiplication of the frame on the slots of `s`, beside the identity on the appended slots;
* `appendSort_apply`: the appended sorts at a slot; `tupRenumber`, `frameMul_tupRenumber`: the frame is unchanged when its
  slots are renumbered along an equality of lengths.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The sorts `s` followed by the sorts `t`**, by recursion on the length of `s`. -/
def appendSort {P : ℕ} (t : Fin P → σ) : {N : ℕ} → (Fin N → σ) → Fin (P + N) → σ
  | 0, _ => t
  | _ + 1, s => Fin.cons (s 0) (appendSort t (Fin.tail s))

/-- **The tuple on the appended sorts** of a tuple on `s` and a tuple on `t`. -/
def tupJoin {P : ℕ} (t : Fin P → σ) : {N : ℕ} → (s : Fin N → σ) → F.Tup s → F.Tup t → F.Tup (appendSort t s)
  | 0, _, _, b => b
  | _ + 1, s, a, b => Fin.cons (α := fun i => F.X (appendSort t s i)) (a 0) (tupJoin t (Fin.tail s) (Fin.tail a) b)

/-- The tuple on `s` and the tuple on `t` of a tuple on the appended sorts. -/
def tupSplit {P : ℕ} (t : Fin P → σ) : {N : ℕ} → (s : Fin N → σ) → F.Tup (appendSort t s) → F.Tup s × F.Tup t
  | 0, _, z => (fun i => i.elim0, z)
  | _ + 1, s, z => (Fin.cons (α := fun i => F.X (s i)) (z 0) (tupSplit t (Fin.tail s) (Fin.tail z)).1,
      (tupSplit t (Fin.tail s) (Fin.tail z)).2)

/-- Splitting a joined tuple recovers its two parts. -/
theorem tupSplit_tupJoin {P : ℕ} (t : Fin P → σ) : ∀ {N : ℕ} (s : Fin N → σ) (a : F.Tup s) (b : F.Tup t),
    F.tupSplit t s (F.tupJoin t s a b) = (a, b)
  | 0, _, a, b => Prod.ext (funext fun i => i.elim0) rfl
  | _ + 1, s, a, b => by
    have ih := tupSplit_tupJoin t (Fin.tail s) (Fin.tail a) b
    refine Prod.ext ?_ ?_
    · show Fin.cons (α := fun i => F.X (s i)) (a 0)
        (F.tupSplit t (Fin.tail s) (F.tupJoin t (Fin.tail s) (Fin.tail a) b)).1 = a
      rw [ih]
      exact Fin.cons_self_tail a
    · show (F.tupSplit t (Fin.tail s) (F.tupJoin t (Fin.tail s) (Fin.tail a) b)).2 = b
      rw [ih]

/-- Joining the two parts of a split tuple recovers the tuple. -/
theorem tupJoin_tupSplit {P : ℕ} (t : Fin P → σ) : ∀ {N : ℕ} (s : Fin N → σ) (z : F.Tup (appendSort t s)),
    F.tupJoin t s (F.tupSplit t s z).1 (F.tupSplit t s z).2 = z
  | 0, _, z => rfl
  | _ + 1, s, z => by
    have ih := tupJoin_tupSplit t (Fin.tail s) (Fin.tail z)
    show Fin.cons (α := fun i => F.X (appendSort t s i)) (z 0)
      (F.tupJoin t (Fin.tail s) (F.tupSplit t (Fin.tail s) (Fin.tail z)).1
        (F.tupSplit t (Fin.tail s) (Fin.tail z)).2) = z
    rw [ih]
    exact Fin.cons_self_tail z

/-- The tuples on the appended sorts are the joins of tuples. -/
def tupJoinEquiv {P : ℕ} (t : Fin P → σ) {N : ℕ} (s : Fin N → σ) : F.Tup s × F.Tup t ≃ F.Tup (appendSort t s) where
  toFun ab := F.tupJoin t s ab.1 ab.2
  invFun z := F.tupSplit t s z
  left_inv ab := F.tupSplit_tupJoin t s ab.1 ab.2
  right_inv z := F.tupJoin_tupSplit t s z

/-- The joining equivalence acts by `tupJoin`. -/
theorem tupJoinEquiv_apply {P : ℕ} (t : Fin P → σ) {N : ℕ} (s : Fin N → σ) (a : F.Tup s) (b : F.Tup t) :
    F.tupJoinEquiv t s (a, b) = F.tupJoin t s a b := rfl

/-- A sum over tuples of an appended sort word is a double sum over the two parts. -/
theorem sum_tupJoin {P : ℕ} (t : Fin P → σ) {N : ℕ} (s : Fin N → σ) {M : Type} [AddCommMonoid M]
    (f : F.Tup (appendSort t s) → M) :
    ∑ z, f z = ∑ a : F.Tup s, ∑ b : F.Tup t, f (F.tupJoin t s a b) := by
  rw [← (F.tupJoinEquiv t s).sum_comp, Fintype.sum_prod_type]
  simp only [tupJoinEquiv_apply]
/-- Joined tuples are equal iff their parts are equal. -/
theorem tupJoin_eq_iff {P : ℕ} (t : Fin P → σ) : ∀ {N : ℕ} (s : Fin N → σ) (a a' : F.Tup s) (b b' : F.Tup t),
    F.tupJoin t s a b = F.tupJoin t s a' b' ↔ a = a' ∧ b = b' := by
  intro N s a a' b b'
  rw [← tupJoinEquiv_apply, ← tupJoinEquiv_apply, (F.tupJoinEquiv t s).apply_eq_iff_eq, Prod.mk.injEq]


variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The cable through appended slots** is the cable through the slots of `s` followed by the cable through the
slots of `t`. -/
theorem cableBlocks_appendSort (Q : ∀ r, Matrix (Y × F.X r) (F.X r × Y) ℂ) {P : ℕ} (t : Fin P → σ) :
    ∀ {N : ℕ} (s : Fin N → σ) (a c : F.Tup s) (b d : F.Tup t),
      cableBlocks (fun i => Q (appendSort t s i)) (F.tupJoin t s a b) (F.tupJoin t s c d) =
        cableBlocks (fun i => Q (s i)) a c * cableBlocks (fun i => Q (t i)) b d
  | 0, s, a, c, b, d => by
    have : cableBlocks (fun i => Q (s i)) a c = 1 := by simp [cableBlocks]
    rw [this, Matrix.one_mul]
    rfl
  | _ + 1, s, a, c, b, d => by
    rw [cableBlocks_succ, cableBlocks_succ (fun i => Q (s i)), Matrix.mul_assoc]
    exact congrArg (passageBlock (Q (s 0)) (a 0) (c 0) * ·)
      (cableBlocks_appendSort Q t (Fin.tail s) (Fin.tail a) (Fin.tail c) b d)

/-- **Summing the frame product over the labels of the left factor at the appended slots** gives the frame product on
the slots of `s`, beside the identity on the appended slots. -/
theorem sum_frameMul_tupJoin {P : ℕ} (t : Fin P → σ) :
    ∀ {N : ℕ} (s : Fin N → σ) (z a x : F.Tup s) (zt xt : F.Tup t),
      ∑ b : F.Tup t, F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s a b, F.tupJoin t s x xt) =
        F.frameMul s z (a, x) * (if zt = xt then 1 else 0)
  | 0, s, z, a, x, zt, xt => by
    rw [frameMul_zero, one_mul]
    exact F.frame_unit_mul t zt xt
  | N + 1, s, z, a, x, zt, xt => by
    have ih := sum_frameMul_tupJoin t (Fin.tail s)
    have hc := F.cableBlocks_appendSort (fun r => F.cross r (s 0)) t (Fin.tail s)
    have rs : ∀ d : F.Tup t, ∑ b : F.Tup t, cableBlocks (fun i => F.cross (t i) (s 0)) d b = 1 :=
      SymPlGH.Evaluation.Frames.cableBlocks_rowSum (fun i => F.cross (t i) (s 0)) (fun i => (F.magic _ _).rowSum)
    rw [F.frameMul_succ (N := N) s]
    simp only [F.frameMul_succ (N := P + N) (appendSort t s)]
    have hb : ∀ b : F.Tup t, (F.tupJoin t s a b 0 = F.tupJoin t s z zt 0) = (a 0 = z 0) := fun b => rfl
    simp only [hb]
    by_cases h0 : a 0 = z 0
    · simp only [h0, ite_true]
      have key : (∑ b : F.Tup t, ∑ c : F.Tup (appendSort t (Fin.tail s)),
          cableBlocks (fun i => F.cross (appendSort t (Fin.tail s) i) (s 0)) c
            (F.tupJoin t (Fin.tail s) (Fin.tail a) b) (z 0) (x 0) *
          F.frameMul (appendSort t (Fin.tail s)) (F.tupJoin t (Fin.tail s) (Fin.tail z) zt)
            (c, F.tupJoin t (Fin.tail s) (Fin.tail x) xt)) =
          (∑ c' : F.Tup (fun i : Fin N => s i.succ), cableBlocks (fun i => F.cross (s i.succ) (s 0)) c' (Fin.tail a)
            (z 0) (x 0) * F.frameMul (fun i : Fin N => s i.succ) (Fin.tail z) (c', Fin.tail x)) *
            (if zt = xt then 1 else 0) := by
        rw [Finset.sum_comm, F.sum_tupJoin t (Fin.tail s), Finset.sum_mul]
        refine Finset.sum_congr rfl fun c' _ => ?_
        have step : ∀ d : F.Tup t, (∑ b : F.Tup t,
            cableBlocks (fun i => F.cross (appendSort t (Fin.tail s) i) (s 0)) (F.tupJoin t (Fin.tail s) c' d)
              (F.tupJoin t (Fin.tail s) (Fin.tail a) b) (z 0) (x 0) *
            F.frameMul (appendSort t (Fin.tail s)) (F.tupJoin t (Fin.tail s) (Fin.tail z) zt)
              (F.tupJoin t (Fin.tail s) c' d, F.tupJoin t (Fin.tail s) (Fin.tail x) xt)) =
            cableBlocks (fun i => F.cross (s i.succ) (s 0)) c' (Fin.tail a) (z 0) (x 0) *
            F.frameMul (appendSort t (Fin.tail s)) (F.tupJoin t (Fin.tail s) (Fin.tail z) zt)
              (F.tupJoin t (Fin.tail s) c' d, F.tupJoin t (Fin.tail s) (Fin.tail x) xt) := by
          intro d
          rw [← Finset.sum_mul]
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
          have e : ∀ b : F.Tup t,
              cableBlocks (fun i => F.cross (appendSort t (Fin.tail s) i) (s 0)) (F.tupJoin t (Fin.tail s) c' d)
                (F.tupJoin t (Fin.tail s) (Fin.tail a) b) =
              cableBlocks (fun i => F.cross (s i.succ) (s 0)) c' (Fin.tail a) *
                cableBlocks (fun i => F.cross (t i) (s 0)) d b := fun b => hc c' (Fin.tail a) d b
          simp only [e]
          rw [← Matrix.sum_apply, ← Matrix.mul_sum, rs d, Matrix.mul_one]
        rw [Finset.sum_congr rfl fun d _ => step d, ← Finset.mul_sum, mul_assoc]
        exact congrArg (HMul.hMul _) (ih (Fin.tail z) c' (Fin.tail x) zt xt)
      exact key
    · simp only [h0, ite_false, Finset.sum_const_zero, zero_mul]

/-- The appended sorts at a slot: the sort of `s` on the first `N` slots, then the sort of `t`. -/
theorem appendSort_apply {P : ℕ} (t : Fin P → σ) : ∀ {N : ℕ} (s : Fin N → σ) (i : Fin (P + N)),
    appendSort t s i = if h : i.val < N then s ⟨i.val, h⟩ else t ⟨i.val - N, by omega⟩
  | 0, s, i => by
    simp only [Nat.not_lt_zero, dite_false, Nat.sub_zero]
    rfl
  | N + 1, s, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, Nat.zero_lt_succ]
      rfl
    · have ih := appendSort_apply t (Fin.tail s) j
      change appendSort t (Fin.tail s) j = _
      rw [ih]
      by_cases h : j.val < N
      · have h' : j.succ.val < N + 1 := by simp only [Fin.val_succ]; omega
        rw [dite_eq_left h, dite_eq_left h']
        rfl
      · have h' : ¬ j.succ.val < N + 1 := by simp only [Fin.val_succ]; omega
        rw [dite_eq_right h, dite_eq_right h']
        congr 1
        exact Fin.ext (by simp only [Fin.val_succ]; omega)

/-- **An element constant on the appended slots.** -/
def appendedConst {P : ℕ} (t : Fin P → σ) {N : ℕ} (s : Fin N → σ) (v : F.Tup s → ℂ) : F.Tup (appendSort t s) → ℂ :=
  fun z => v (F.tupSplit t s z).1

/-- **The left multiplication by an element constant on the appended slots** is the left multiplication of the frame
on the slots of `s`, beside the identity on the appended slots. -/
theorem leftMulM_appendedConst {P : ℕ} (t : Fin P → σ) {N : ℕ} (s : Fin N → σ) (v : F.Tup s → ℂ) (z x : F.Tup s)
    (zt xt : F.Tup t) :
    leftMulM (F.frameMul (appendSort t s)) (F.appendedConst t s v) (F.tupJoin t s z zt) (F.tupJoin t s x xt) =
      leftMulM (F.frameMul s) v z x * (if zt = xt then 1 else 0) := by
  simp only [leftMulM, Matrix.of_apply]
  rw [F.sum_tupJoin t s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [appendedConst, tupSplit_tupJoin]
  rw [← Finset.sum_mul, F.sum_frameMul_tupJoin t s z a x zt xt]
  ring

/-- `leftMulM_appendedConst` as matrices, read through the joins. -/
theorem leftMulM_appendedConst_eq {P : ℕ} (t : Fin P → σ) {N : ℕ} (s : Fin N → σ) (v : F.Tup s → ℂ) :
    leftMulM (F.frameMul (appendSort t s)) (F.appendedConst t s v) =
      (leftMulM (F.frameMul s) v ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)).submatrix (F.tupJoinEquiv t s).symm
        (F.tupJoinEquiv t s).symm := by
  ext z x
  rw [← F.tupJoin_tupSplit t s z, ← F.tupJoin_tupSplit t s x, leftMulM_appendedConst]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have e : ∀ w : F.Tup (appendSort t s), (F.tupJoinEquiv t s).symm w = F.tupSplit t s w := fun _ => rfl
  rw [e, e, tupSplit_tupJoin, tupSplit_tupJoin]

/-- **The tuples renumbered along an equality of lengths** of sorts that agree. -/
def tupRenumber {n n' : ℕ} (h : n = n') {u : Fin n → σ} {u' : Fin n' → σ} (hu : ∀ i, u i = u' (Fin.cast h i)) :
    F.Tup u ≃ F.Tup u' := by
  subst h
  have e : u = u' := funext fun i => (hu i).trans (congrArg u' (Fin.cast_eq_self i))
  subst e
  exact Equiv.refl _

/-- **The frame is unchanged when its slots are renumbered** along an equality of lengths. -/
theorem frameMul_tupRenumber {n n' : ℕ} (h : n = n') {u : Fin n → σ} {u' : Fin n' → σ}
    (hu : ∀ i, u i = u' (Fin.cast h i)) (z a x : F.Tup u) :
    F.frameMul u' (F.tupRenumber h hu z) (F.tupRenumber h hu a, F.tupRenumber h hu x) = F.frameMul u z (a, x) := by
  subst h
  have e : u = u' := funext fun i => (hu i).trans (congrArg u' (Fin.cast_eq_self i))
  subst e
  rfl

end SymPlGH.Evaluation.Frames.CodeFamily
