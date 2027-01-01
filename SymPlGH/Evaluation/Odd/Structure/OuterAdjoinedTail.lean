module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMerges
public import SymPlGH.Evaluation.Frames.FrameAppendConst

/-!
# The last adjoined pairs as a word beside the frame of the first pairs (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a bundle),
Section 13.

For `p = pB + pD` adjoined pairs:

* `adjoinedSort_add_apply`: the sorts of the frame with `p` pairs are those of the frame with `pB` pairs followed by
  the sorts of `pD` pairs;
* `adjoinedSplit`: a tuple of the frame with `p` pairs is a tuple of the frame with `pB` pairs and the labels of the
  last `pD` pairs;
* `leftMulM_adjoinedTailConst`: the left multiplication by an element that does not depend on the last `pD` pairs is
  the left multiplication of the frame with `pB` pairs beside the identity on the labels of the last pairs;
* `comm_adjoinedSplit`: a map commuting with these left multiplications, read with the labels of the last pairs moved
  into the word, commutes with every left multiplication of the frame with `pB` pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- Arity bookkeeping for splitting the adjoined pairs. -/
theorem adjoinedSort_add_len {p pB pD : ℕ} (hp : p = pB + pD) :
    O.n + 2 * p + 2 = 2 * pD + (O.n + 2 * pB + 2) := by
  subst hp; ring

/-- **The sorts of the frame with `pB + pD` pairs** are those of the frame with `pB` pairs followed by the sorts of
`pD` pairs. -/
theorem adjoinedSort_add_apply {p pB pD : ℕ} (hp : p = pB + pD) (i : Fin (O.n + 2 * p + 2)) :
    adjoinedSort F O p i =
      CodeFamily.appendSort (pairSorts pD) (adjoinedSort F O pB) (Fin.cast (adjoinedSort_add_len F O hp) i) := by
  rw [adjoinedSort_apply, CodeFamily.appendSort_apply]
  simp only [Fin.val_cast]
  by_cases h1 : i.val < O.n + 2 * pB + 2
  · rw [dite_eq_left h1, adjoinedSort_apply]
  · rw [dite_eq_right h1]
    have h2 : ¬ i.val < O.n + 2 := by omega
    rw [dite_eq_right h2]
    simp only [pairSorts, decide_eq_decide]
    omega

/-- **A tuple of the frame with `pB + pD` pairs** is a tuple of the frame with `pB` pairs and the labels of the last
`pD` pairs. -/
def adjoinedSplit {p pB pD : ℕ} (hp : p = pB + pD) :
    F.Tup (adjoinedSort F O p) ≃ F.Tup (adjoinedSort F O pB) × F.Tup (pairSorts pD) :=
  (F.tupRenumber (adjoinedSort_add_len F O hp) (adjoinedSort_add_apply F O hp)).trans
    (F.tupJoinEquiv (pairSorts pD) (adjoinedSort F O pB)).symm

/-- An element of the frame with `pB + pD` pairs that does not depend on the last `pD` pairs. -/
def adjoinedTailConst {p pB pD : ℕ} (hp : p = pB + pD) (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    F.Tup (adjoinedSort F O p) → ℂ :=
  fun z => v (adjoinedSplit F O hp z).1

/-- **The left multiplication by an element that does not depend on the last pairs** is the left multiplication of
the frame with the first pairs beside the identity on the labels of the last pairs. -/
theorem leftMulM_adjoinedTailConst {p pB pD : ℕ} (hp : p = pB + pD) (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    leftMulM (F.frameMul (adjoinedSort F O p)) (adjoinedTailConst F O hp v) =
      (leftMulM (F.frameMul (adjoinedSort F O pB)) v ⊗ₖ
        (1 : Matrix (F.Tup (pairSorts pD)) (F.Tup (pairSorts pD)) ℂ)).submatrix (adjoinedSplit F O hp)
        (adjoinedSplit F O hp) := by
  set R := F.tupRenumber (adjoinedSort_add_len F O hp) (adjoinedSort_add_apply F O hp)
  have key := F.leftMulM_appendedConst_eq (pairSorts pD) (adjoinedSort F O pB) v
  ext z x
  have e1 : leftMulM (F.frameMul (adjoinedSort F O p)) (adjoinedTailConst F O hp v) z x =
      leftMulM (F.frameMul (CodeFamily.appendSort (pairSorts pD) (adjoinedSort F O pB)))
        (F.appendedConst (pairSorts pD) (adjoinedSort F O pB) v) (R z) (R x) := by
    simp only [leftMulM, Matrix.of_apply]
    rw [← R.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [F.frameMul_tupRenumber]
    rfl
  rw [e1, key]
  rfl

/-- The coordinates of the frame with `pB + pD` pairs beside a word and `Y`, with the labels of the last pairs moved
into the word. -/
def adjoinedTailWordEquiv {p pB pD : ℕ} (hp : p = pB + pD) (W Y : Type) :
    (F.Tup (adjoinedSort F O pB) × (F.Tup (pairSorts pD) × W)) × Y ≃ (F.Tup (adjoinedSort F O p) × W) × Y :=
  ((Equiv.prodAssoc _ _ _).symm.trans ((adjoinedSplit F O hp).symm.prodCongr (Equiv.refl W))).prodCongr
    (Equiv.refl Y)

/-- **A map commuting with the left multiplications by the elements that do not depend on the last pairs**, read with
the labels of the last pairs moved into the word, commutes with every left multiplication of the frame with the first
pairs. -/
theorem comm_adjoinedSplit {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
    {p pB pD : ℕ} (hp : p = pB + pD)
    (X : Matrix ((F.Tup (adjoinedSort F O p) × W) × Y) ((F.Tup (adjoinedSort F O p) × W) × Y) ℂ)
    (hX : ∀ v : F.Tup (adjoinedSort F O pB) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O p)) (adjoinedTailConst F O hp v) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O p)) (adjoinedTailConst F O hp v) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)))
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    ((leftMulM (F.frameMul (adjoinedSort F O pB)) v ⊗ₖ
        (1 : Matrix (F.Tup (pairSorts pD) × W) (F.Tup (pairSorts pD) × W) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        X.submatrix (adjoinedTailWordEquiv F O hp W Y) (adjoinedTailWordEquiv F O hp W Y) =
      X.submatrix (adjoinedTailWordEquiv F O hp W Y) (adjoinedTailWordEquiv F O hp W Y) *
        ((leftMulM (F.frameMul (adjoinedSort F O pB)) v ⊗ₖ
          (1 : Matrix (F.Tup (pairSorts pD) × W) (F.Tup (pairSorts pD) × W) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hA : ((leftMulM (F.frameMul (adjoinedSort F O pB)) v ⊗ₖ
        (1 : Matrix (F.Tup (pairSorts pD) × W) (F.Tup (pairSorts pD) × W) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (((leftMulM (F.frameMul (adjoinedSort F O p)) (adjoinedTailConst F O hp v) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ))).submatrix (adjoinedTailWordEquiv F O hp W Y) (adjoinedTailWordEquiv F O hp W Y) := by
    rw [leftMulM_adjoinedTailConst]
    refine Matrix.ext fun i j => ?_
    obtain ⟨⟨a, d, w⟩, y⟩ := i
    obtain ⟨⟨a', d', w'⟩, y'⟩ := j
    simp only [adjoinedTailWordEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply,
      Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Prod.map_apply, Equiv.refl_apply, Equiv.apply_symm_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hd : d = d' <;> by_cases hw : w = w' <;> simp [hd, hw]
  rw [hA, Matrix.submatrix_mul_equiv, hX]
  exact (Matrix.submatrix_mul_equiv X _ (adjoinedTailWordEquiv F O hp W Y) (adjoinedTailWordEquiv F O hp W Y)
    (adjoinedTailWordEquiv F O hp W Y)).symm

end SymPlGH.Evaluation.Odd
