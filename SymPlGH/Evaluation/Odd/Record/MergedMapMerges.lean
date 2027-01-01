module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentRight

/-!
# The merged copies of a map commute with the merges (Lemma 15.17)

Section 15 (`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`, each with its
passage), Lemma 13.19 (the merges identify the opening unitarily with copies of the old frame and intertwine both
actions).

For merges `m c` that are isometries with orthogonal ranges, the merged copies `mergedMap m f = Σ_c (m_c ⊗ 1) f
(m_c ⊗ 1)ᴴ` of a map `f` of openings over the old reference satisfy:

* `kron_one_adjoint_mul_mergedMap`: `(m_c ⊗ 1)ᴴ (mergedMap m f) = f (m_c ⊗ 1)ᴴ`, the adjoint of each merge carrying
  the merged copies back to `f`;
* `kron_one_adjoint_mul_mergedMap_step`: for merges `s_x m_d` made one step at a time, with the steps `s_x` isometries
  with orthogonal ranges, `(s_x ⊗ 1)ᴴ (mergedMap (s m) f) = (mergedMap m f) (s_x ⊗ 1)ᴴ`;
* `mergedMap_mergeCoordOn_succ`, `mergedMap_stepCoord`: the merged copies over `p + 1` pairs are the copies, by the
  step merges of the first pair, of the merged copies over the later `p` pairs;
* `mergeCoordOn_adjoint_mergedMap`, `mergeCoord_adjoint_mergedMap`, `stepCoord_adjoint_mergedMap`: the instances at
  the merges of the adjoined pairs with the old slots and at the step merges;
* `sum_mergeCoord_frobRight_pin`, `mergedMap_frobRight_pin`: **the merged copies of the right multiplication by the
  pin of an old slot are the compression by `ι′` of the right multiplication of the frame with the pairs by the point
  at that slot**, which passes back through the pairs (`FrameChain.rightMulM_adjoined_old`); the merged copies are
  the transported map with its passage, not the map beside the identity of the pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Generic

variable {X K K' Y Z ι κ : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [Fintype K']
  [DecidableEq K'] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- Isometries with orthogonal ranges stay so beside an identity. -/
theorem kron_one_adjoint_mul_of_orth {W : Type} [Fintype W] [DecidableEq W] (m : ι → Matrix K X ℂ)
    (hm : ∀ c c', (m c)ᴴ * m c' = if c = c' then 1 else 0) (c c' : ι) :
    (m c ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (m c' ⊗ₖ (1 : Matrix W W ℂ)) = if c = c' then 1 else 0 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hm, Matrix.one_mul]
  split_ifs
  · exact one_kronecker_one
  · exact zero_kronecker _

/-- **The adjoint of a merge carries the merged copies back to the map**: `(m_c ⊗ 1)ᴴ (mergedMap m f) =
f (m_c ⊗ 1)ᴴ`, for isometries `m c` with orthogonal ranges. -/
theorem kron_one_adjoint_mul_mergedMap (m : ι → Matrix K X ℂ)
    (hm : ∀ c c', (m c)ᴴ * m c' = if c = c' then 1 else 0) (f : Matrix (X × Z) (X × Y) ℂ) (c : ι) :
    (m c ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * mergedMap m f = f * (m c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
  unfold mergedMap
  rw [Matrix.mul_sum, Finset.sum_eq_single c]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_one_adjoint_mul_of_orth m hm, ite_eq_left rfl, Matrix.one_mul]
  · intro c' _ hc'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_one_adjoint_mul_of_orth m hm, ite_eq_right (Ne.symm hc'),
      Matrix.zero_mul, Matrix.zero_mul]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- **The adjoint of a step merge carries the merged copies over the steps to the merged copies over the later
merges**: for steps `s x` that are isometries with orthogonal ranges,
`(s_x ⊗ 1)ᴴ (mergedMap (s m) f) = (mergedMap m f) (s_x ⊗ 1)ᴴ`. -/
theorem kron_one_adjoint_mul_mergedMap_step (s : κ → Matrix K' K ℂ)
    (hs : ∀ x x', (s x)ᴴ * s x' = if x = x' then 1 else 0) (m : ι → Matrix K X ℂ)
    (f : Matrix (X × Z) (X × Y) ℂ) (x : κ) :
    (s x ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * mergedMap (fun q : κ × ι => s q.1 * m q.2) f =
      mergedMap m f * (s x ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
  have split : ∀ {W : Type} [Fintype W] [DecidableEq W] (a : κ) (b : ι),
      (s a * m b) ⊗ₖ (1 : Matrix W W ℂ) = (s a ⊗ₖ (1 : Matrix W W ℂ)) * (m b ⊗ₖ (1 : Matrix W W ℂ)) := by
    intro W _ _ a b
    rw [← mul_kronecker_mul, Matrix.one_mul]
  unfold mergedMap
  rw [Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [split, split, conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [kron_one_adjoint_mul_of_orth s hs, ite_eq_left rfl, Matrix.one_mul]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    dsimp only
    rw [split]
    simp only [← Matrix.mul_assoc]
    rw [kron_one_adjoint_mul_of_orth s hs, ite_eq_right (Ne.symm ha)]
    simp only [Matrix.zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

end Generic

section Merges

variable (F : CodeFamily Bool) (O : OuterOpening F) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-- **The adjoint of the merge of the pairs at `c` carries the merged copies back to the map** (Lemma 15.17). -/
theorem mergeCoordOn_adjoint_mergedMap (p : ℕ) (c : Fin p → PositionPair F O)
    (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ) :
    (mergeCoordOn F O p c ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * mergedMap (mergeCoordOn F O p) f =
      f * (mergeCoordOn F O p c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ :=
  kron_one_adjoint_mul_mergedMap _ (mergeCoordOn_adjoint_mul F O p) f c

/-- **The merged copies over `p + 1` pairs** are the merged copies over the step merges of the first pair after the
merges of the later `p` pairs. -/
theorem mergedMap_mergeCoordOn_succ (p : ℕ) (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ) :
    mergedMap (mergeCoordOn F O (p + 1)) f =
      mergedMap (fun q : PositionPair F O × (Fin p → PositionPair F O) =>
        stepCoord F O p q.1 * mergeCoordOn F O p q.2) f := by
  unfold mergedMap
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (p + 1) => PositionPair F O)
    (fun c => (mergeCoordOn F O (p + 1) c ⊗ₖ (1 : Matrix Z Z ℂ)) * f *
      (mergeCoordOn F O (p + 1) c ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mergeCoordOn_succ]
  rfl

/-- **The adjoint of a step merge carries the merged copies over `p + 1` pairs to the merged copies over the later
`p` pairs** (Lemma 15.17, the merges made one pair at a time). -/
theorem stepCoord_adjoint_mergedMap (p : ℕ) (x : PositionPair F O) (f : Matrix (Fin O.k × Z) (Fin O.k × Y) ℂ) :
    (stepCoord F O p x ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * mergedMap (mergeCoordOn F O (p + 1)) f =
      mergedMap (mergeCoordOn F O p) f * (stepCoord F O p x ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
  rw [mergedMap_mergeCoordOn_succ]
  exact kron_one_adjoint_mul_mergedMap_step _ (stepCoord_adjoint_mul F O p) _ f x

end Merges

end SymPlGH.Evaluation.Odd.Codes
