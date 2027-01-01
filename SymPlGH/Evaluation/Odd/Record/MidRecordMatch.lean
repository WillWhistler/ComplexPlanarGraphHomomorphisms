module

public import SymPlGH.Evaluation.Odd.Record.MidActSliceEntries

/-!
# A reading of legs on a moved state in the middle, renumbered (Section 15)

Section 15.

Let a reading `P` of a pair of legs read, at the coordinate of a state `w` inserted in the middle between `a` and
`v`, the action in the middle `mid (k w)` at renumbered coordinates (`P(r, (a, w, v)) = mid_(k w)(e r, (e a, e v))`),
let the moves `B_i` of the first letter be renumbered matrices `b_i`, and the states `E_i` be weights `κ` of their
renumbered coordinates. Then the product of `P` with the sum of the Kronecker forms `B_i ⊗ (E_i ⊗ 1)` is, entrywise,
the sum `Σ_(t', w, p) κ(t', w, p) mid_w ((bF t' bY p₁) ⊗ 1)` at the renumbered coordinates (`mid_record_match`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

/-- **A reading of legs on a moved state in the middle, renumbered** (Section 15). -/
theorem mid_record_match {Rw C Cc D M Wm V C2 U Y₁ Y₂ Wk Pt Hz K : Type} [Fintype C] [Fintype D] [Fintype M]
    [Fintype Wm] [Fintype V] [DecidableEq V] [Fintype U] [Fintype Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Wk]
    [Fintype Pt] [Fintype Hz] [Fintype K]
    (φ : C ≃ D × M) (ψ : M ≃ Wm × V) (colE : Cc ≃ D × C2) (χ : C2 ≃ U × V) (P : Matrix Rw C ℂ)
    (BF : Pt → Matrix D D ℂ) (BY : Hz → Matrix D D ℂ) (Ec : (Pt × Hz) × K → Matrix Wm U ℂ)
    (mid : Wk → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (eR : Rw → Y₁ × Y₂) (ea : D ≃ Y₁) (ev : V → Y₂) (kw : Wm ≃ Wk)
    (hP : ∀ r a w v, P r (φ.symm (a, ψ.symm (w, v))) = mid (kw w) (eR r) (ea a, ev v))
    (bF : Pt → Matrix Y₁ Y₁ ℂ) (hBF : ∀ t' x y, BF t' x y = bF t' (ea x) (ea y))
    (bY : Hz → Matrix Y₁ Y₁ ℂ) (hBY : ∀ z' x y, BY z' x y = bY z' (ea x) (ea y))
    (κ : Pt → Wk → Hz × K → ℂ) (hEc : ∀ i w u, Ec i w u = κ i.1.1 (kw w) (i.1.2, i.2)) (r : Rw) (c : Cc) :
    (P * ∑ i, ((BF i.1.1 * BY i.1.2) ⊗ₖ (Ec i ⊗ₖ (1 : Matrix V V ℂ)).submatrix ψ χ).submatrix φ colE) r c =
      (∑ t', ∑ w', ∑ p : Hz × K, κ t' w' p • (mid w' * ((bF t' * bY p.1) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))))
        (eR r) (ea (colE c).1, ev (χ (colE c).2).2) := by
  rw [mid_mul_sum_apply]
  have hBB : ∀ (t' : Pt) (z' : Hz) (a b : D), (BF t' * BY z') a b = (bF t' * bY z') (ea a) (ea b) := by
    intro t' z' a b
    simp only [Matrix.mul_apply, hBF, hBY]
    exact Fintype.sum_equiv ea _ _ fun _ => rfl
  simp only [hP, hBB, hEc]
  have hE : ∀ (k : ℂ) (A : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (B : Matrix Y₁ Y₁ ℂ) (x : Y₁ × Y₂) (a : Y₁) (b : Y₂),
      (k • (A * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))) x (a, b) = ∑ a', A x (a', b) * B a' a * k := by
    intro k A B x a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => by ring
  simp only [Matrix.sum_apply, hE]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t' _ => ?_
  simp only [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv kw _ _ fun w => ?_
  exact Fintype.sum_equiv ea _ _ fun a => rfl

/-- **Conjugation by the matrix of a map of coordinates renumbers.** -/
theorem selectMat_conj_apply {V W : Type} [Fintype W] [DecidableEq W] (U : Matrix V W ℂ) (f : V → W)
    (hU : ∀ x u, U x u = if u = f x then 1 else 0) (M : Matrix W W ℂ) (x y : V) :
    (U * M * Uᴴ) x y = M (f x) (f y) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hU, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp [apply_ite star]

/-- **Conjugation by a matrix renumbered from a matrix of the coordinates** reads the conjugate. -/
theorem renumMat_conj_apply {V W n : Type} [Fintype W] [DecidableEq W] [Fintype n] [DecidableEq n]
    (U : Matrix V W ℂ) (u : Matrix n n ℂ) (g : V → n) (f : W ≃ n) (hU : ∀ x w, U x w = u (g x) (f w))
    (A : Matrix n n ℂ) (x y : V) :
    (U * A.submatrix f f * Uᴴ) x y = (u * A * uᴴ) (g x) (g y) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, hU]
  refine Fintype.sum_equiv f _ _ fun w => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Fintype.sum_equiv f _ _ fun w' => rfl

end SymPlGH.Evaluation.Odd.Record
