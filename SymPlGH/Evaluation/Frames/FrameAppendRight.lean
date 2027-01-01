module

public import SymPlGH.Evaluation.Frames.FrameAppendConst
public import SymPlGH.Evaluation.Frames.CompressedPassage
public import SymPlGH.Evaluation.Frames.CarrierTensor

/-!
# Right multiplication by elements constant on appended slots, through a passage (Lemma 13.19 and Section 15)

See Lemma 13.19 and Section 15.

For sorts `s` followed by sorts `t` (`appendSort t s`):

* `tailCross`: the crossing of a tuple on `s` through the codes of a tuple on `t`, slot by slot;
* `sum_frameMul_tupJoin_right`: summing the frame product over the labels of the right factor at the appended slots
  gives the frame product on the slots of `s` after the right factor has crossed the appended labels of the left
  factor;
* `sum_cableBlocks_tupJoin`: summed over the appended labels of one end, the cable through the appended slots is the
  cable through the slots of `s`;
* `rightActM_appendedConst`: **the right action through the inverse passage of an element constant on the appended
  slots** is the right action of the frame on `s` through the passage of the carrier after the crossing of the
  appended labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The crossing of a tuple on `s` through the codes of a tuple on `t`**: `tailCross t s w y zt xt` is the
coefficient of the tuple `w` on `s` and the labels `zt` on `t` when `y` crosses the codes `xt`, slot by slot. -/
def tailCross {P : ℕ} (t : Fin P → σ) : {N : ℕ} → (s : Fin N → σ) → F.Tup s → F.Tup s → F.Tup t → F.Tup t → ℂ
  | 0, _, _, _, zt, xt => if zt = xt then 1 else 0
  | _ + 1, s, w, y, zt, xt => ∑ A : F.Tup t, cableBlocks (fun j => F.cross (t j) (s 0)) A xt (w 0) (y 0) *
      tailCross t (Fin.tail s) (Fin.tail w) (Fin.tail y) zt A

/-- Recursive formula for the tail crossing. -/
theorem tailCross_succ {P : ℕ} (t : Fin P → σ) {N : ℕ} (s : Fin (N + 1) → σ) (w y : F.Tup s) (zt xt : F.Tup t) :
    F.tailCross t s w y zt xt = ∑ A : F.Tup t, cableBlocks (fun j => F.cross (t j) (s 0)) A xt (w 0) (y 0) *
      F.tailCross t (Fin.tail s) (Fin.tail w) (Fin.tail y) zt A := rfl

/-- **Summing the frame product over the appended labels of the right factor** gives the frame product on the slots
of `s` after the right factor has crossed the appended labels of the left factor. -/
theorem sum_frameMul_tupJoin_right {P : ℕ} (t : Fin P → σ) :
    ∀ {N : ℕ} (s : Fin N → σ) (z x y : F.Tup s) (zt xt : F.Tup t),
      ∑ b : F.Tup t, F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s x xt, F.tupJoin t s y b) =
        ∑ w : F.Tup s, F.frameMul s z (x, w) * F.tailCross t s w y zt xt
  | 0, s, z, x, y, zt, xt => by
    have u : ∀ w : F.Tup s, w = y := fun w => funext fun i => i.elim0
    rw [Fintype.sum_eq_single y (fun w hw => absurd (u w) hw), frameMul_zero, one_mul]
    exact F.frame_mul_unit t zt xt
  | N + 1, s, z, x, y, zt, xt => by
    have ih := sum_frameMul_tupJoin_right t (Fin.tail s)
    have hc := F.cableBlocks_appendSort (fun r => F.cross r (s 0)) t (Fin.tail s)
    by_cases h0 : x 0 = z 0
    · have lhs : ∀ b : F.Tup t,
          F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s x xt, F.tupJoin t s y b) =
          ∑ cs : F.Tup (Fin.tail s), ∑ ct : F.Tup t, ∑ m : F.X (s 0),
            cableBlocks (fun i => F.cross (s i.succ) (s 0)) cs (Fin.tail x) (z 0) m *
              cableBlocks (fun i => F.cross (t i) (s 0)) ct xt m (y 0) *
              F.frameMul (appendSort t (Fin.tail s)) (F.tupJoin t (Fin.tail s) (Fin.tail z) zt)
                (F.tupJoin t (Fin.tail s) cs ct, F.tupJoin t (Fin.tail s) (Fin.tail y) b) := by
        intro b
        rw [F.frameMul_succ (N := P + N) (appendSort t s),
          ite_eq_left_of_eq_true _ _ (eq_true (show F.tupJoin t s x xt 0 = F.tupJoin t s z zt 0 from h0))]
        show (∑ a : F.Tup (appendSort t (Fin.tail s)), cableBlocks (fun i => F.cross (appendSort t (Fin.tail s) i)
            (s 0)) a (F.tupJoin t (Fin.tail s) (Fin.tail x) xt) (z 0) (y 0) *
            F.frameMul (appendSort t (Fin.tail s)) (F.tupJoin t (Fin.tail s) (Fin.tail z) zt)
              (a, F.tupJoin t (Fin.tail s) (Fin.tail y) b)) = _
        rw [F.sum_tupJoin t (Fin.tail s)]
        refine Finset.sum_congr rfl fun cs _ => Finset.sum_congr rfl fun ct _ => ?_
        rw [hc cs (Fin.tail x) ct xt, Matrix.mul_apply, Finset.sum_mul]
        rfl
      rw [Finset.sum_congr rfl fun b _ => lhs b, Finset.sum_comm]
      have step : ∀ cs : F.Tup (Fin.tail s), (∑ b : F.Tup t, ∑ ct : F.Tup t, ∑ m : F.X (s 0),
          cableBlocks (fun i => F.cross (s i.succ) (s 0)) cs (Fin.tail x) (z 0) m *
            cableBlocks (fun i => F.cross (t i) (s 0)) ct xt m (y 0) *
            F.frameMul (appendSort t (Fin.tail s)) (F.tupJoin t (Fin.tail s) (Fin.tail z) zt)
              (F.tupJoin t (Fin.tail s) cs ct, F.tupJoin t (Fin.tail s) (Fin.tail y) b)) =
          ∑ ct : F.Tup t, ∑ m : F.X (s 0), ∑ w : F.Tup (Fin.tail s),
            cableBlocks (fun i => F.cross (s i.succ) (s 0)) cs (Fin.tail x) (z 0) m *
              cableBlocks (fun i => F.cross (t i) (s 0)) ct xt m (y 0) *
              (F.frameMul (Fin.tail s) (Fin.tail z) (cs, w) * F.tailCross t (Fin.tail s) w (Fin.tail y) zt ct) := by
        intro cs
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ct _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact congrArg _ (ih (Fin.tail z) cs (Fin.tail y) zt ct)
      rw [Finset.sum_congr rfl fun cs _ => step cs]
      simp only [F.sum_tup_succ s, Fin.cons_zero, Fin.tail_cons, F.frameMul_succ s z x, h0, ite_true,
        F.tailCross_succ t s, Finset.sum_mul, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun cs _ =>
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ => Finset.sum_comm))).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ct _ => Finset.sum_congr rfl fun cs _ => ?_
      simp only [headCross]
      change _ = _ * F.frameMul (Fin.tail s) (Fin.tail z) (cs, w) * _
      ring
    · have hl : ∀ b : F.Tup t,
          F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s x xt, F.tupJoin t s y b) = 0 := by
        intro b
        rw [F.frameMul_succ (N := P + N) (appendSort t s)]
        exact ite_eq_right_iff.mpr fun h => absurd h h0
      simp only [hl, Finset.sum_const_zero, F.frameMul_succ s z x, h0, ite_false, zero_mul]

/-- The blocks of a cable of magic arrays sum to the identity along each column. -/
theorem cableBlocks_colSum_of {Y : Type} [Fintype Y] [DecidableEq Y] :
    ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (Q : ∀ i, Matrix (Y × D i) (D i × Y) ℂ), (∀ i c, ∑ a, passageBlock (Q i) a c = 1) →
      ∀ c, ∑ a, cableBlocks Q a c = 1
  | 0, D, _, _, Q, _, c => by
    simp [cableBlocks]
  | k + 1, D, _, _, Q, h, c => by
    have ih := cableBlocks_colSum_of (fun i => Q i.succ) (fun i => h i.succ) (fun i : Fin k => c i.succ)
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    simp only [h 0 (c 0), Matrix.one_mul, ih]

/-- **Summed over the appended labels of one end, the cable through the appended slots is the cable through the
slots of `s`** (the column sums of the passages). -/
theorem sum_cableBlocks_tupJoin {Y : Type} [Fintype Y] [DecidableEq Y] (Q : ∀ r, Matrix (Y × F.X r) (F.X r × Y) ℂ)
    (hQ : ∀ r c, ∑ a, passageBlock (Q r) a c = 1) {P : ℕ} (t : Fin P → σ) {N : ℕ} (s : Fin N → σ) (b w : F.Tup s)
    (st : F.Tup t) :
    ∑ bt : F.Tup t, cableBlocks (fun i => Q (appendSort t s i)) (F.tupJoin t s b bt) (F.tupJoin t s w st) =
      cableBlocks (fun i => Q (s i)) b w := by
  simp only [F.cableBlocks_appendSort Q t s]
  rw [← Matrix.mul_sum, cableBlocks_colSum_of (fun i => Q (t i)) (fun i => hQ (t i)) st, Matrix.mul_one]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The right action through the inverse passage of an element constant on the appended slots** (Lemma 13.19 and
Section 15): with the appended labels `zt`, `xt` of the two ends, it is the right action of the frame on the slots
of `s` through the inverse passage of the carrier, after the crossing of the right factor through the codes `xt`. -/
theorem rightActM_appendedConst (P : F.Carrier Y) {Pn : ℕ} (t : Fin Pn → σ) {N : ℕ} (s : Fin N → σ)
    (v : F.Tup s → ℂ) (z x : F.Tup s) (zt xt : F.Tup t) (y y' : Y) :
    rightActM (F.frameMul (appendSort t s)) (F.framePassage P (appendSort t s))ᴴ (F.appendedConst t s v)
        (F.tupJoin t s z zt, y) (F.tupJoin t s x xt, y') =
      ∑ w : F.Tup s, F.frameMul s z (x, w) * ∑ w' : F.Tup s, F.tailCross t s w w' zt xt *
        ∑ b : F.Tup s, star (cableBlocks (fun i => P.pass (s i)) b w' y' y) * v b := by
  have hcol : ∀ r c, ∑ a, passageBlock (P.pass r) a c = 1 := fun r => (P.magic r).columnSum
  simp only [rightActM, Matrix.of_apply, Matrix.conjTranspose_apply]
  have inner : ∀ S : F.Tup (appendSort t s),
      ∑ B, star (F.framePassage P (appendSort t s) (y', B) (S, y)) * F.appendedConst t s v B =
        ∑ b : F.Tup s, star (cableBlocks (fun i => P.pass (s i)) b (F.tupSplit t s S).1 y' y) * v b := by
    intro S
    rw [← F.tupJoin_tupSplit t s S, F.sum_tupJoin t s]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [appendedConst, tupSplit_tupJoin]
    rw [← Finset.sum_mul, ← star_sum]
    congr 2
    have e := congrFun (congrFun (F.sum_cableBlocks_tupJoin P.pass hcol t s b (F.tupSplit t s S).1
      (F.tupSplit t s S).2) y') y
    rw [Matrix.sum_apply] at e
    exact e
  simp only [inner]
  rw [F.sum_tupJoin t s]
  simp only [tupSplit_tupJoin, ← Finset.sum_mul]
  simp only [F.sum_frameMul_tupJoin_right t s, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The cable through the tensor of two carriers** is the cable through the second followed by the cable through the
first, contracted over the intermediate labels. -/
theorem cableBlocks_tensor (Q : F.Carrier Z) (P : F.Carrier Y) :
    ∀ {N : ℕ} (s : Fin N → σ) (b w : F.Tup s) (C A : Z) (y' y : Y),
      cableBlocks (fun i => (Q.tensor P).pass (s i)) b w (C, y') (A, y) =
        ∑ h : F.Tup s, cableBlocks (fun i => Q.pass (s i)) h w C A * cableBlocks (fun i => P.pass (s i)) b h y' y
  | 0, s, b, w, C, A, y', y => by
    have u : ∀ h : F.Tup s, h = b := fun h => funext fun i => i.elim0
    rw [Fintype.sum_eq_single b (fun h hh => absurd (u h) hh)]
    simp only [cableBlocks, List.ofFn_zero, List.prod_nil, Matrix.one_apply, Prod.mk.injEq]
    by_cases hC : C = A <;> by_cases hy : y' = y <;> simp [hC, hy]
  | N + 1, s, b, w, C, A, y', y => by
    have ih := cableBlocks_tensor Q P (Fin.tail s)
    have hb : ∀ (M : Z) (m : Y), (Q.tensor P).pass (s 0) ((C, y'), b 0) (w 0, (M, m)) =
        ∑ h0 : F.X (s 0), Q.pass (s 0) (C, h0) (w 0, M) * P.pass (s 0) (y', b 0) (h0, m) := fun M m =>
      successiveCarrierPassage_apply _ _ C y' (b 0) (w 0) M m
    have e : ∀ (M : Z) (m : Y), cableBlocks (fun i => (Q.tensor P).pass (s i.succ)) (Fin.tail b) (Fin.tail w)
        (M, m) (A, y) = ∑ h : F.Tup (Fin.tail s), cableBlocks (fun i => Q.pass (s i.succ)) h (Fin.tail w) M A *
          cableBlocks (fun i => P.pass (s i.succ)) (Fin.tail b) h m y := fun M m =>
      ih (Fin.tail b) (Fin.tail w) M A m y
    rw [F.cableBlocks_head s, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [passageBlock, hb, e, F.sum_tup_succ s, F.cableBlocks_head s (fun r => Q.pass r),
      F.cableBlocks_head s (fun r => P.pass r), Fin.cons_zero, Fin.tail_cons, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum]
    refine (Finset.sum_congr rfl fun M _ => (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun h0 _ => Finset.sum_comm))).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun M _ => ?_
    ring

/-- **The cable through a carrier of tuples on `t` whose passages are the crossings with the codes of the tuple**
is the crossing `tailCross`, conjugated. -/
theorem star_cableBlocks_of_cross (Q : F.Carrier Z) {Pn : ℕ} (t : Fin Pn → σ) (ε : Z ≃ F.Tup t)
    (hQ : ∀ r (x x' : F.X r) (A C : Z), star (Q.pass r (A, x) (x', C)) =
      cableBlocks (fun j => F.cross (t j) r) (ε C) (ε A) x' x) :
    ∀ {N : ℕ} (s : Fin N → σ) (h w : F.Tup s) (C A : Z),
      star (cableBlocks (fun i => Q.pass (s i)) h w C A) = F.tailCross t s w h (ε A) (ε C)
  | 0, s, h, w, C, A => by
    simp only [cableBlocks, List.ofFn_zero, List.prod_nil, Matrix.one_apply, tailCross, ε.apply_eq_iff_eq]
    by_cases hC : C = A
    · simp [hC]
    · simp [hC, Ne.symm hC]
  | N + 1, s, h, w, C, A => by
    have ih := star_cableBlocks_of_cross Q t ε hQ (Fin.tail s)
    rw [F.cableBlocks_head s, Matrix.mul_apply, star_sum, F.tailCross_succ, ← ε.sum_comp]
    refine Finset.sum_congr rfl fun M _ => ?_
    have e2 : star (cableBlocks (fun i => Q.pass (s i.succ)) (Fin.tail h) (Fin.tail w) M A) =
        F.tailCross t (Fin.tail s) (Fin.tail w) (Fin.tail h) (ε A) (ε M) := ih (Fin.tail h) (Fin.tail w) M A
    rw [star_mul', e2]
    congr 1
    exact hQ (s 0) (h 0) (w 0) C M

/-- **The right action through the inverse passage of an element constant on the appended slots, as
matrices** (Lemma 13.19 and Section 15): read with the appended labels moved beside the carrier
through `ε`, it is the right action of
the frame on the slots of `s` through the inverse passage of the tensor of a carrier `Q` of the appended labels,
passed by the crossings with their codes (`hQ`), with `P`. -/
theorem rightActM_appendedConst_eq (P : F.Carrier Y) (Q : F.Carrier Z) {Pn : ℕ} (t : Fin Pn → σ)
    (ε : Z ≃ F.Tup t)
    (hQ : ∀ r (x x' : F.X r) (A C : Z), star (Q.pass r (A, x) (x', C)) =
      cableBlocks (fun j => F.cross (t j) r) (ε C) (ε A) x' x) {N : ℕ} (s : Fin N → σ) (v : F.Tup s → ℂ) :
    rightActM (F.frameMul (appendSort t s)) (F.framePassage P (appendSort t s))ᴴ (F.appendedConst t s v) =
      (rightActM (F.frameMul s) (F.framePassage (Q.tensor P) s)ᴴ v).submatrix
        (fun p => ((F.tupSplit t s p.1).1, (ε.symm (F.tupSplit t s p.1).2, p.2)))
        (fun p => ((F.tupSplit t s p.1).1, (ε.symm (F.tupSplit t s p.1).2, p.2))) := by
  ext ⟨z', y⟩ ⟨x', y'⟩
  rw [← F.tupJoin_tupSplit t s z', ← F.tupJoin_tupSplit t s x', rightActM_appendedConst]
  simp only [Matrix.submatrix_apply, tupSplit_tupJoin, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun w _ => congrArg _ ?_
  have e : ∀ b : F.Tup s, star (F.framePassage (Q.tensor P) s ((ε.symm (F.tupSplit t s x').2, y'), b)
      (w, (ε.symm (F.tupSplit t s z').2, y))) = ∑ h : F.Tup s, F.tailCross t s w h (F.tupSplit t s z').2
        (F.tupSplit t s x').2 * star (cableBlocks (fun i => P.pass (s i)) b h y' y) := by
    intro b
    change star (cableBlocks (fun i => (Q.tensor P).pass (s i)) b w _ _) = _
    rw [cableBlocks_tensor, star_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [star_mul', star_cableBlocks_of_cross F Q t ε hQ, ε.apply_symm_apply, ε.apply_symm_apply]
  simp only [e, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b _ => by ring

end SymPlGH.Evaluation.Frames.CodeFamily
