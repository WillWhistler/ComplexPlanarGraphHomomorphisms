module

public import SymPlGH.Paper.Section15StepsBundlesBraidSymmetry
public import SymPlGH.Paper.Section15StepsBothSidesListPass

/-!
# Section 15.11, Lemmas 15.57 and 15.59: the braid of two blocks of lists

For two blocks of lists of sorts `s` and `t` (`𝒪_s ⊗ 𝒪_t`, the sorts `s` followed by `t`), the **block braid**
`β : 𝒪_s ⊗ 𝒪_t → 𝒪_t ⊗ 𝒪_s` is the passage of the list wire `s` through the tuples on `t`, read through the joins of
tuples: `β (a ⊗ b) = P_{s, 𝒪_t} (a ⊗ b)`, the tuple `a` on `s` passed by the tuple `b` on `t` (`blockBraid_apply`).
It is unitary, carries the unit to the unit and the product of `𝒪_s ⊗ 𝒪_t` to that of `𝒪_t ⊗ 𝒪_s`
(`blockBraid_mul`): the product of a list algebra on two blocks carries the second factor of the first block past the
first of the second block by the crossing of the codes, and the two crossings of the blocks are inverse
(`framePassage_tupCarrier_symm`).

* `cableBlocks_hom`: a map of carriers natural for the codes is natural for the cable of the list wire;
* `listBlockPass_mul_left`, `listBlockPass_mul_right`, `listBlockPass_unitary_apply`: the passage `P_{s, 𝒪_t}` is natural for the
  products of both blocks, and unitary, in entries;
* `blockBraid`, `blockBraid_apply`, `blockBraid_iso`, `blockBraid_coiso`, `blockBraid_unit`, `blockBraid_mul`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hom

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- **A map of carriers natural for the codes is natural for the cable of every list wire.** -/
theorem cableBlocks_hom {P : F.Carrier X} {Q : F.Carrier Y} {f : Matrix Y X ℂ} (hf : CodeFamily.Carrier.Hom P Q f) :
    ∀ {N : ℕ} (w : Fin N → σ) (a c : F.Tup w),
      cableBlocks (fun i => Q.pass (w i)) a c * f = f * cableBlocks (fun i => P.pass (w i)) a c
  | 0, w, a, c => by simp [cableBlocks]
  | N + 1, w, a, c => by
    have ih := cableBlocks_hom hf (Fin.tail w) (Fin.tail a) (Fin.tail c)
    rw [F.cableBlocks_head w (fun r => Q.pass r), F.cableBlocks_head w (fun r => P.pass r), Matrix.mul_assoc]
    change _ * (cableBlocks (fun i => Q.pass (Fin.tail w i)) (Fin.tail a) (Fin.tail c) * f) = _
    rw [ih, ← Matrix.mul_assoc, hf (w 0), Matrix.mul_assoc]
    rfl

end Hom

section Block

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- The passage `P_{s, 𝒪_t}` of the list wire `s` through the tuples on `t`. -/
abbrev listBlockPass : Matrix (F.Tup t × F.Tup s) (F.Tup s × F.Tup t) ℂ := F.framePassage (tupCarrier F t) s

/-- **The passage of the list wire is natural for the product of its lists**, in entries. -/
theorem listBlockPass_mul_left (b' : F.Tup t) (a' x w : F.Tup s) (zt : F.Tup t) :
    ∑ z, listBlockPass F s t (b', a') (z, zt) * F.frameMul s z (x, w) =
      ∑ a1, ∑ a2, ∑ b1, F.frameMul s a' (a1, a2) * listBlockPass F s t (b', a1) (x, b1) *
        listBlockPass F s t (b1, a2) (w, zt) := by
  have hN := framePassage_natural F s (tupCarrier F t)
  unfold MatrixPassNatural at hN
  have h := congrFun (congrFun hN (b', a')) ((x, w), zt)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [h, Fintype.sum_eq_single b' (fun y hy => by simp [Ne.symm hy])]
  simp only [if_true]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  ring

/-- **The passage of the list wire is natural for the product of the tuples it passes**, in entries. -/
theorem listBlockPass_mul_right (b' : F.Tup t) (a' z : F.Tup s) (A yt : F.Tup t) :
    ∑ zt, listBlockPass F s t (b', a') (z, zt) * F.frameMul t zt (A, yt) =
      ∑ p, ∑ q, ∑ a1, F.frameMul t b' (p, q) * listBlockPass F s t (p, a1) (z, A) * listBlockPass F s t (q, a') (a1, yt) := by
  have hc := cableBlocks_hom (SymPlGH.Paper.Section15.frameMul_hom F t) s a' z
  have h := congrFun (congrFun hc b') (A, yt)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h
  change ∑ zt, cableBlocks (fun i => (tupCarrier F t).pass (s i)) a' z b' zt * F.frameMul t zt (A, yt) = _
  rw [h]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [F.cableBlocks_tensor (tupCarrier F t) (tupCarrier F t) s a' z p A q yt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [← mul_assoc]
  rfl

/-- **The passage of the list wire is unitary**, in entries. -/
theorem listBlockPass_unitary_apply (p : F.Tup t) (a3 : F.Tup s) (C : F.Tup t) (h : F.Tup s) :
    ∑ w, ∑ A, listBlockPass F s t (p, a3) (w, A) * star (listBlockPass F s t (C, h) (w, A)) =
      if p = C ∧ a3 = h then 1 else 0 := by
  have hu := (framePassage_unitary F s (tupCarrier F t)).1
  have e := congrFun (congrFun hu (p, a3)) (C, h)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
  exact e

/-- The crossing of the tuples on `t` through those on `s` is the inverse of `P_{s, 𝒪_t}`. -/
theorem tailCross_eq_blockPass (w h : F.Tup s) (A C : F.Tup t) :
    F.tailCross t s w h A C = star (listBlockPass F s t (C, h) (w, A)) := by
  have e := F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s h w C A
  simp only [Equiv.refl_apply] at e
  rw [← e]
  rfl

/-- The crossing of the tuples on `s` through those on `t` is `P_{s, 𝒪_t}`. -/
theorem tailCross_swap_eq_blockPass (W : F.Tup t) (yt : F.Tup t) (a x : F.Tup s) :
    F.tailCross s t W yt a x = listBlockPass F s t (W, a) (x, yt) := by
  rw [← tailCross_star F s t x a yt W, tailCross_eq_blockPass, star_star]

end Block

section Sums

variable {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ M : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄] [Fintype α₅]
  [Fintype α₆] [Fintype α₇] [Fintype α₈] [AddCommMonoid M]

theorem brd_sum4_last (g : α₁ → α₂ → α₃ → α₄ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ b, ∑ c, ∑ d, ∑ a, g a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ p : α₁ × α₂ × α₃ × α₄, g p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ b, ∑ c, ∑ d, ∑ a, g a b c d = ∑ p : α₂ × α₃ × α₄ × α₁, g p.2.2.2 p.1 p.2.1 p.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      invFun := fun q => (q.2.2.2, q.1, q.2.1, q.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem brd_sum8 (g : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → M) :
    ∑ a, ∑ b, ∑ c₁, ∑ c₂, ∑ c₃, ∑ c₄, ∑ c₅, ∑ c₆, g a b c₁ c₂ c₃ c₄ c₅ c₆ =
      ∑ c₁, ∑ c₂, ∑ c₃, ∑ c₄, ∑ c₅, ∑ c₆, ∑ a, ∑ b, g a b c₁ c₂ c₃ c₄ c₅ c₆ := by
  have h1 : ∑ a, ∑ b, ∑ c₁, ∑ c₂, ∑ c₃, ∑ c₄, ∑ c₅, ∑ c₆, g a b c₁ c₂ c₃ c₄ c₅ c₆ =
      ∑ p : α₁ × α₂ × α₃ × α₄ × α₅ × α₆ × α₇ × α₈,
        g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c₁, ∑ c₂, ∑ c₃, ∑ c₄, ∑ c₅, ∑ c₆, ∑ a, ∑ b, g a b c₁ c₂ c₃ c₄ c₅ c₆ =
      ∑ p : α₃ × α₄ × α₅ × α₆ × α₇ × α₈ × α₁ × α₂,
        g p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.1, p.2.1)
      invFun := fun q => (q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1,
        q.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem brd_sum6 (g : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → M) :
    ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ a₅, ∑ a₆, g a₁ a₂ a₃ a₄ a₅ a₆ =
      ∑ a₄, ∑ a₆, ∑ a₃, ∑ a₂, ∑ a₅, ∑ a₁, g a₁ a₂ a₃ a₄ a₅ a₆ := by
  have h1 : ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ a₅, ∑ a₆, g a₁ a₂ a₃ a₄ a₅ a₆ =
      ∑ p : α₁ × α₂ × α₃ × α₄ × α₅ × α₆, g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ a₄, ∑ a₆, ∑ a₃, ∑ a₂, ∑ a₅, ∑ a₁, g a₁ a₂ a₃ a₄ a₅ a₆ =
      ∑ p : α₄ × α₆ × α₃ × α₂ × α₅ × α₁, g p.2.2.2.2.2 p.2.2.2.1 p.2.2.1 p.1 p.2.2.2.2.1 p.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.1, p.2.2.2.2.1, p.1)
      invFun := fun q => (q.2.2.2.2.2, q.2.2.2.1, q.2.2.1, q.1, q.2.2.2.2.1, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

end Sums

section BlockBraid

variable (F : CodeFamily Bool) {N : ℕ} (s t : Fin N → Bool)

/-- **The block braid** `β : 𝒪_s ⊗ 𝒪_t → 𝒪_t ⊗ 𝒪_s` (proofs of Lemmas 15.57 and 15.59): the passage of the list wire
`s` through the tuples on `t`, read through the joins of tuples. -/
def blockBraid : Matrix (F.Tup (CodeFamily.appendSort s t)) (F.Tup (CodeFamily.appendSort t s)) ℂ :=
  (listBlockPass F s t).submatrix (F.tupJoinEquiv s t).symm (F.tupJoinEquiv t s).symm

/-- **The block braid on joined tuples**: the tuple `a` on `s` beside the tuple `b` on `t` goes to the tuple on `t`
beside the tuple on `s` by the passage of `a` through `b`. -/
theorem blockBraid_apply (b' : F.Tup t) (a' a : F.Tup s) (b : F.Tup t) :
    blockBraid F s t (F.tupJoin s t b' a') (F.tupJoin t s a b) = listBlockPass F s t (b', a') (a, b) := by
  show listBlockPass F s t ((F.tupJoinEquiv s t).symm (F.tupJoinEquiv s t (b', a')))
    ((F.tupJoinEquiv t s).symm (F.tupJoinEquiv t s (a, b))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem blockBraid_iso : (blockBraid F s t)ᴴ * blockBraid F s t = 1 := by
  rw [blockBraid, conjTranspose_submatrix, submatrix_mul_equiv, (framePassage_unitary F s (tupCarrier F t)).2,
    submatrix_one_equiv]

theorem blockBraid_coiso : blockBraid F s t * (blockBraid F s t)ᴴ = 1 := by
  rw [blockBraid, conjTranspose_submatrix, submatrix_mul_equiv, (framePassage_unitary F s (tupCarrier F t)).1,
    submatrix_one_equiv]

/-- **The block braid carries the unit to the unit.** -/
theorem blockBraid_unit : blockBraid F s t *ᵥ F.frameUnit (CodeFamily.appendSort t s) =
    F.frameUnit (CodeFamily.appendSort s t) := by
  funext Z
  obtain ⟨⟨b', a'⟩, rfl⟩ := (F.tupJoinEquiv s t).surjective Z
  simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
  rw [F.sum_tupJoin t s]
  simp only [CodeFamily.tupJoinEquiv_apply, blockBraid_apply]
  have hr := SymPlGH.Evaluation.Frames.cableBlocks_rowSum (fun i => (tupCarrier F t).pass (s i))
    (fun i => ((tupCarrier F t).magic (s i)).rowSum) a'
  rw [Finset.sum_comm]
  have e : ∀ b : F.Tup t, ∑ a : F.Tup s, listBlockPass F s t (b', a') (a, b) =
      (∑ c, cableBlocks (fun i => (tupCarrier F t).pass (s i)) a' c) b' b := by
    intro b
    rw [Matrix.sum_apply]
    rfl
  simp only [e, hr, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]


/-- **The block braid carries the product of `𝒪_s ⊗ 𝒪_t` to that of `𝒪_t ⊗ 𝒪_s`.** -/
theorem blockBraid_mul : blockBraid F s t * F.frameMul (CodeFamily.appendSort t s) =
    F.frameMul (CodeFamily.appendSort s t) * (blockBraid F s t ⊗ₖ blockBraid F s t) := by
  ext Z XY
  obtain ⟨X, Y⟩ := XY
  obtain ⟨⟨b', a'⟩, rfl⟩ := (F.tupJoinEquiv s t).surjective Z
  obtain ⟨⟨x, xt⟩, rfl⟩ := (F.tupJoinEquiv t s).surjective X
  obtain ⟨⟨y, yt⟩, rfl⟩ := (F.tupJoinEquiv t s).surjective Y
  simp only [CodeFamily.tupJoinEquiv_apply]
  rw [Matrix.mul_apply, F.sum_tupJoin t s, Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin s t]
  simp only [F.sum_tupJoin s t, blockBraid_apply F s t, kroneckerMap_apply, F.frameMul_appendSort t s,
    F.frameMul_appendSort s t, tailCross_eq_blockPass F s t, tailCross_swap_eq_blockPass F s t]
  have E1 := listBlockPass_mul_left F s t
  have E2 := listBlockPass_mul_right F s t
  have E3 := listBlockPass_unitary_apply F s t
  calc (∑ z, ∑ zt, (listBlockPass F s t) (b', a') (z, zt) * ∑ w, ∑ A, F.frameMul s z (x, w) * star ((listBlockPass F s t) (xt, y) (w, A)) * F.frameMul t zt (A, yt))
      = ∑ w, ∑ A, (∑ zt, (∑ z, (listBlockPass F s t) (b', a') (z, zt) * F.frameMul s z (x, w)) * F.frameMul t zt (A, yt)) *
          star ((listBlockPass F s t) (xt, y) (w, A)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [brd_sum4]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun A _ =>
          Finset.sum_congr rfl fun zt _ => Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = ∑ w, ∑ A, (∑ a1, ∑ a2, ∑ b1, F.frameMul s a' (a1, a2) * (listBlockPass F s t) (b', a1) (x, b1) *
          ∑ zt, (listBlockPass F s t) (b1, a2) (w, zt) * F.frameMul t zt (A, yt)) * star ((listBlockPass F s t) (xt, y) (w, A)) := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun A _ => ?_
        congr 1
        simp only [E1, Finset.sum_mul, Finset.mul_sum]
        rw [brd_sum4_last]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun zt _ => ?_
        ring
    _ = ∑ a1, ∑ a2, ∑ b1, ∑ p, ∑ q, ∑ a3, F.frameMul s a' (a1, a2) * (listBlockPass F s t) (b', a1) (x, b1) * F.frameMul t b1 (p, q) *
          (listBlockPass F s t) (q, a2) (a3, yt) * ∑ w, ∑ A, (listBlockPass F s t) (p, a3) (w, A) * star ((listBlockPass F s t) (xt, y) (w, A)) := by
        simp only [E2, Finset.mul_sum, Finset.sum_mul]
        rw [brd_sum8]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun A _ => ?_
        ring
    _ = ∑ a1, ∑ a2, ∑ b1, ∑ q, F.frameMul s a' (a1, a2) * (listBlockPass F s t) (b', a1) (x, b1) * F.frameMul t b1 (xt, q) * (listBlockPass F s t) (q, a2) (y, yt) := by
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b1 _ => ?_
        simp only [E3]
        rw [Fintype.sum_eq_single xt (fun p hp => by simp [hp])]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Fintype.sum_eq_single y (fun a3 ha => by simp [ha])]
        simp
    _ = ∑ a1, ∑ a2, ∑ q, F.frameMul s a' (a1, a2) * (listBlockPass F s t) (q, a2) (y, yt) * ∑ b1, (listBlockPass F s t) (b', a1) (x, b1) * F.frameMul t b1 (xt, q) := by
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b1 _ => ?_
        ring
    _ = ∑ a1, ∑ a2, ∑ q, ∑ p, ∑ W, ∑ a4, F.frameMul s a' (a1, a2) * (listBlockPass F s t) (q, a2) (y, yt) *
          (F.frameMul t b' (p, W) * (listBlockPass F s t) (p, a4) (x, xt) * (listBlockPass F s t) (W, a1) (a4, q)) := by
        simp only [E2, Finset.mul_sum]
    _ = ∑ p, ∑ q', ∑ p2, ∑ q2, (∑ W, ∑ A', F.frameMul t b' (p, W) * (listBlockPass F s t) (W, A') (q', p2) * F.frameMul s a' (A', q2)) *
          ((listBlockPass F s t) (p, q') (x, xt) * (listBlockPass F s t) (p2, q2) (y, yt)) := by
        rw [brd_sum6]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun a1 _ => ?_
        ring


end BlockBraid

section Natural

variable {X X' X₂ X₂' D : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X₂]
  [DecidableEq X₂] [Fintype X₂'] [DecidableEq X₂'] [Fintype D] [DecidableEq D]

/-- **Maps of passages read in other coordinates.** -/
theorem commutesPass_submatrix {c : Matrix (X × D) (D × X) ℂ} {c' : Matrix (X' × D) (D × X') ℂ} {f : Matrix X' X ℂ}
    (h : CommutesPass c c' f) (e : X₂ ≃ X) (e' : X₂' ≃ X') :
    CommutesPass (c.submatrix (fun p => (e p.1, p.2)) (fun p => (p.1, e p.2)))
      (c'.submatrix (fun p => (e' p.1, p.2)) (fun p => (p.1, e' p.2))) (f.submatrix e' e) := by
  rw [commutesPass_iff_block] at h ⊢
  intro a b
  have h1 : passageBlock (c.submatrix (fun p => (e p.1, p.2)) (fun p => (p.1, e p.2))) a b =
      (passageBlock c a b).submatrix e e := rfl
  have h2 : passageBlock (c'.submatrix (fun p => (e' p.1, p.2)) (fun p => (p.1, e' p.2))) a b =
      (passageBlock c' a b).submatrix e' e' := rfl
  rw [h1, h2, submatrix_mul_equiv, submatrix_mul_equiv, h a b]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y Z : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- **The inverse of a unitary map of carriers natural for the codes is natural for the codes.** -/
theorem carrierHom_adjoint {P : F.Carrier Y} {Q : F.Carrier Z} {f : Matrix Z Y ℂ} (h : CodeFamily.Carrier.Hom P Q f)
    (iso : fᴴ * f = 1) (coiso : f * fᴴ = 1) : CodeFamily.Carrier.Hom Q P fᴴ := by
  intro r a b
  calc passageBlock (P.pass r) a b * fᴴ = fᴴ * (f * passageBlock (P.pass r) a b) * fᴴ := by
        rw [← Matrix.mul_assoc fᴴ f, iso, Matrix.one_mul]
    _ = fᴴ * (passageBlock (Q.pass r) a b * f) * fᴴ := by rw [h r a b]
    _ = fᴴ * passageBlock (Q.pass r) a b := by rw [Matrix.mul_assoc, Matrix.mul_assoc, coiso, Matrix.mul_one]

end Natural

section BlockPassNatural

variable (F : CodeFamily Bool) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The passage of a wire through the lists on two blocks** is the passage through the first block followed by the
passage through the second, read through the joins of tuples. -/
theorem listRhoPass_appendSort {N M : ℕ} (s : Fin N → Bool) (t : Fin M → Bool) :
    listRhoPass F (CodeFamily.appendSort t s) P =
      (successiveCarrierPassage (listRhoPass F s P) (listRhoPass F t P)).submatrix
        (fun p => ((F.tupJoinEquiv t s).symm p.1, p.2)) (fun p => (p.1, (F.tupJoinEquiv t s).symm p.2)) := by
  ext ⟨Z, y⟩ ⟨y', Z'⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (F.tupJoinEquiv t s).surjective Z
  obtain ⟨⟨a', b'⟩, rfl⟩ := (F.tupJoinEquiv t s).surjective Z'
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  rw [successiveCarrierPassage_apply]
  simp only [listRhoPass, conjTranspose_apply]
  change star (cableBlocks (fun i => P.pass (CodeFamily.appendSort t s i)) (F.tupJoin t s a' b')
    (F.tupJoin t s a b) y' y) = _
  rw [F.cableBlocks_appendSort (fun r => P.pass r) t s a' a b' b, Matrix.mul_apply, star_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [star_mul']
  rfl

variable {N : ℕ} (s t : Fin N → Bool)

/-- **The block braid is natural for the passage of every wire through the lists** (the Yang–Baxter relation of the
wire with the two blocks of lists). -/
theorem blockBraid_pass :
    CommutesPass (listRhoPass F (CodeFamily.appendSort t s) P) (listRhoPass F (CodeFamily.appendSort s t) P)
      (blockBraid F s t) := by
  have hu : CodeFamily.Carrier.Hom (P.tensor (tupCarrier F t)) ((tupCarrier F t).tensor P) (listRhoPass F t P) :=
    carrierHom_adjoint (SymPlGH.Paper.Section15.framePassage_hom F t P) (framePassage_unitary F t P).2
      (framePassage_unitary F t P).1
  have h := rhoPass_framePassage_comm (F := F) (w := s) P (tupCarrier F t) hu
  obtain ⟨u1, u2⟩ := framePassage_unitary F s (tupCarrier F t)
  have h' := h.adjoint_of_unitary (by rw [conjTranspose_conjTranspose]; exact u1) (by rw [conjTranspose_conjTranspose]; exact u2)
  rw [conjTranspose_conjTranspose] at h'
  have h2 := commutesPass_submatrix h' (F.tupJoinEquiv t s).symm (F.tupJoinEquiv s t).symm
  rw [listRhoPass_appendSort F P s t, listRhoPass_appendSort F P t s]
  exact h2

end BlockPassNatural

section BlockPlace

variable (F : CodeFamily Bool)

/-- **A code passes the tuples fixing the unit of the tuples.** -/
theorem tupCarrier_block_ones {M : ℕ} (t : Fin M → Bool) (r : Bool) (x' x : F.X r) :
    passageBlock ((tupCarrier F t).pass r) x' x *ᵥ (fun _ => (1 : ℂ)) = if x' = x then (fun _ => 1) else (0 : F.Tup t → ℂ) := by
  funext B'
  have hc := CodeFamily.cableBlocks_colSum_of (fun j => F.cross (t j) r)
    (fun j c => (F.magic (t j) r).columnSum c) B'
  have e : (passageBlock ((tupCarrier F t).pass r) x' x *ᵥ (fun _ => (1 : ℂ))) B' =
      star ((∑ B, cableBlocks (fun j => F.cross (t j) r) B B') x x') := by
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.sum_apply, star_sum]
    rfl
  rw [e, hc, Matrix.one_apply]
  by_cases h : x' = x
  · simp [h]
  · simp [h, Ne.symm h]

/-- **The cable of the codes through the tuples fixes the unit of the tuples.** -/
theorem tupCable_ones {M : ℕ} (t : Fin M → Bool) : ∀ {N : ℕ} (s : Fin N → Bool) (a' a : F.Tup s),
    cableBlocks (fun i => (tupCarrier F t).pass (s i)) a' a *ᵥ (fun _ => (1 : ℂ)) =
      if a' = a then (fun _ => 1) else (0 : F.Tup t → ℂ)
  | 0, s, a', a => by
    have h : a' = a := funext fun i => i.elim0
    simp [cableBlocks, h]
  | N + 1, s, a', a => by
    have ih := tupCable_ones t (Fin.tail s) (Fin.tail a') (Fin.tail a)
    rw [F.cableBlocks_head s (fun r => (tupCarrier F t).pass r), ← Matrix.mulVec_mulVec]
    split_ifs at ih with ht
    · erw [ih]
      rw [tupCarrier_block_ones]
      by_cases h0 : a' 0 = a 0
      · have : a' = a := (F.tup_eq_iff s a' a).2 ⟨h0, ht⟩
        simp [this]
      · have : a' ≠ a := fun e => h0 (e ▸ rfl)
        simp [h0, this]
    · erw [ih]
      have : a' ≠ a := fun e => ht (e ▸ rfl)
      simp [this]

variable {N : ℕ} (s t : Fin N → Bool)

/-- **The block braid carries an element constant on the second block to the same element on the second block,
constant on the first.** -/
theorem blockBraid_appendedConst (v : F.Tup s → ℂ) :
    blockBraid F s t *ᵥ F.appendedConst t s v = fun Z => v (F.tupSplit s t Z).2 := by
  funext Z
  obtain ⟨⟨b', a'⟩, rfl⟩ := (F.tupJoinEquiv s t).surjective Z
  simp only [Matrix.mulVec, dotProduct, CodeFamily.tupJoinEquiv_apply, CodeFamily.tupSplit_tupJoin]
  rw [F.sum_tupJoin t s]
  simp only [blockBraid_apply F s t, CodeFamily.appendedConst, CodeFamily.tupSplit_tupJoin]
  have e : ∀ a : F.Tup s, ∑ b : F.Tup t, listBlockPass F s t (b', a') (a, b) * v a =
      (if a' = a then (1 : ℂ) else 0) * v a := by
    intro a
    rw [← Finset.sum_mul]
    congr 1
    have := congrFun (tupCable_ones F t s a' a) b'
    simp only [Matrix.mulVec, dotProduct, mul_one] at this
    change ∑ x, cableBlocks (fun i => (tupCarrier F t).pass (s i)) a' a b' x = _
    rw [this]
    split_ifs <;> rfl
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end BlockPlace

end SymPlGH.Paper.Section15Steps
