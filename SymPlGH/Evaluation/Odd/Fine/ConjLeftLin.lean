module

public import SymPlGH.Evaluation.Odd.Fine.OpenedRightTensor

/-!
# A map commuting with the left multiplications, conjugated by the passage of a frame with pairs (Lemma 13.19)

Lemma 13.19 (the left action on an opening is left multiplication; the passage is natural for the
product), Lemma 15.17 (the frame with pairs passing a word: the old frame by its compressed passage,
the pairs by theirs).

* `passage_mul_leftAction`: for a passage `c` natural for the product, `c (L_a ⊗ 1) = N_a c` with
  `N_a = ∑_t g_t ⊗ L_(e_t)`: the left multiplier passes the carrier and multiplies on the left there;
* `conj_successive_leftLin`: **a map `G` of the frame with pairs commuting with the left multiplications of the old
  frame, beside a word and conjugated by the passage of the frame with pairs through the word, still commutes with
  them**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {W Z Xc : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Fintype Xc] [DecidableEq Xc]

/-- The coordinate point `e_t` of the reference. -/
def refCoordPt (t : X) : Matrix X Unit ℂ := Matrix.of fun i _ => if i = t then 1 else 0

/-- The carrier block of the passage of the left multiplier. -/
def passLeftBlock (c : Matrix (W × X) (X × W) ℂ) (a : Matrix X Unit ℂ) (t : X) : Matrix W W ℂ :=
  Matrix.of fun w w₂ => ∑ u, c (w, t) (u, w₂) * a u ()

/-- **The left multiplier passes the carrier**: `c (L_a ⊗ 1) = (∑_t g_t ⊗ L_(e_t)) c`, entrywise. -/
theorem passage_mul_leftAction_apply (c : Matrix (W × X) (X × W) ℂ)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    (a : Matrix X Unit ℂ) (w : W) (t t₁ : X) (w₁ : W) :
    ∑ t', c (w, t) (t', w₁) * frobeniusLeftAction m a t' t₁ =
      ∑ w₂, ∑ s, (∑ t₂, passLeftBlock c a t₂ w w₂ * frobeniusLeftAction m (refCoordPt t₂) t s) * c (w₂, s) (t₁, w₁) := by
  simp only [frobeniusLeftAction_apply, refCoordPt, passLeftBlock, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  have h : ∀ u, ∑ t', c (w, t) (t', w₁) * m t' (u, t₁) =
      ∑ y₁, ∑ s, ∑ t₂, c (y₁, s) (t₁, w₁) * c (w, t₂) (u, y₁) * m t (t₂, s) := fun u => passMul w t u t₁ w₁
  calc ∑ t', ∑ u, c (w, t) (t', w₁) * (m t' (u, t₁) * a u ())
      = ∑ u, (∑ t', c (w, t) (t', w₁) * m t' (u, t₁)) * a u () := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u, (∑ y₁, ∑ s, ∑ t₂, c (y₁, s) (t₁, w₁) * c (w, t₂) (u, y₁) * m t (t₂, s)) * a u () := by
        simp only [h]
    _ = _ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        exact Finset.sum_congr rfl fun u _ => by ring

include laws in
/-- **A map commuting with the left multiplications, conjugated by the passage of the frame with pairs through a word,
commutes with them** (Lemma 13.19): `K = Π′ ⊗ 1` with `Π′` the successive passage of the old frame (natural for the
product) and the pairs; `Kᴴ (1 ⊗ G) K` commutes with `L_a ⊗ 1` when `G` does. -/
theorem conj_successive_leftLin (Pw : Matrix (W × X) (X × W) ℂ) (Sp : Matrix (W × Z) (Z × W) ℂ)
    (passMul : ∀ y' v x y'' y, ∑ t, Pw (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, Pw (y₁, s) (y'', y) * Pw (y', t) (x, y₁) * m v (t, s))
    (K : Matrix (W × ((X × Z) × Xc)) (((X × Z) × W) × Xc) ℂ)
    (hK : K = (successiveCablePassage Pw Sp ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc W (X × Z) Xc).symm id)
    (hK₁ : K * Kᴴ = 1) (hK₂ : Kᴴ * K = 1) (G : Matrix ((X × Z) × Xc) ((X × Z) × Xc) ℂ)
    (hG : ∀ a : Matrix X Unit ℂ, G * ((frobeniusLeftAction m a ⊗ₖ (1 : Matrix Z Z ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      ((frobeniusLeftAction m a ⊗ₖ (1 : Matrix Z Z ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) * G) (a : Matrix X Unit ℂ) :
    Kᴴ * ((1 : Matrix W W ℂ) ⊗ₖ G) * K *
        (((frobeniusLeftAction m a ⊗ₖ (1 : Matrix Z Z ℂ)) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) =
      (((frobeniusLeftAction m a ⊗ₖ (1 : Matrix Z Z ℂ)) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) *
        (Kᴴ * ((1 : Matrix W W ℂ) ⊗ₖ G) * K) := by
  set L' := ((frobeniusLeftAction m a ⊗ₖ (1 : Matrix Z Z ℂ)) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)
  set Nf : Matrix (W × ((X × Z) × Xc)) (W × ((X × Z) × Xc)) ℂ := ∑ t₂, passLeftBlock Pw a t₂ ⊗ₖ
    ((frobeniusLeftAction m (refCoordPt t₂) ⊗ₖ (1 : Matrix Z Z ℂ)) ⊗ₖ (1 : Matrix Xc Xc ℂ)) with hNf
  have hPi : ∀ w t z t' z' w', successiveCablePassage Pw Sp (w, (t, z)) ((t', z'), w') =
      ∑ w₂, Pw (w, t) (t', w₂) * Sp (w₂, z) (z', w') := by
    intro w t z t' z' w'
    simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]
  have hKL : K * L' = Nf * K := by
    rw [hK]
    ext ⟨w, ⟨t, z⟩, x⟩ ⟨⟨⟨t₁, z₁⟩, w₁⟩, x₁⟩
    simp only [hNf, L', Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id,
      Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hPi]
    by_cases hx : x = x₁
    · simp only [hx, ite_true]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ite_mul, zero_mul]
      have hP := passage_mul_leftAction_apply Pw passMul a w t t₁
      calc ∑ x', (∑ y, Pw (w, t) (x', y) * Sp (y, z) (z₁, w₁)) * frobeniusLeftAction m a x' t₁
          = ∑ y, (∑ x', Pw (w, t) (x', y) * frobeniusLeftAction m a x' t₁) * Sp (y, z) (z₁, w₁) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ y, (∑ w₂, ∑ s, (∑ t₂, passLeftBlock Pw a t₂ w w₂ * frobeniusLeftAction m (refCoordPt t₂) t s) *
              Pw (w₂, s) (t₁, y)) * Sp (y, z) (z₁, w₁) := by simp only [hP]
        _ = _ := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w₂ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun _ _ => by ring
    · simp [hx]
  have hGN : ((1 : Matrix W W ℂ) ⊗ₖ G) * Nf = Nf * ((1 : Matrix W W ℂ) ⊗ₖ G) := by
    rw [hNf, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hG]
  calc Kᴴ * ((1 : Matrix W W ℂ) ⊗ₖ G) * K * L' = Kᴴ * (((1 : Matrix W W ℂ) ⊗ₖ G) * Nf) * K := by
        rw [Matrix.mul_assoc _ K L', hKL]; simp only [Matrix.mul_assoc]
    _ = Kᴴ * Nf * (K * Kᴴ) * ((1 : Matrix W W ℂ) ⊗ₖ G) * K := by
        rw [hGN, hK₁]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = Kᴴ * (K * L') * Kᴴ * ((1 : Matrix W W ℂ) ⊗ₖ G) * K := by
        rw [hKL]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc Kᴴ K L', hK₂, Matrix.one_mul]; simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine
