module

public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule

/-!
# A map natural for the old right actions through a word commutes with every left-linear action beside the passage
Lemma 13.19, Lemma 15.17

Lemma 13.19 (`F(Y) = K ⊗ Y` with the right action `cᴴ (1 ⊗ R) c`), Lemma 15.17.

For a special dagger Frobenius reference `K`, a passage `c : K ⊗ X → X ⊗ K` and a map `f` of `K ⊗ X` commuting with
the opened right actions `cᴴ (1 ⊗ R_t) c`:

* `besideBlock σ w w'`: the block at `(w, w')` of a map of `K ⊗ W`; it is a right multiplication when `σ` commutes with
  the left multiplications beside `W` (`besideBlock_eq_frobRight`);
* `besideConj_comm`: **`f ⊗ 1_W` commutes with `Bᴴ (1_X ⊗ σ) B`**, `B = c ⊗ 1_W`, for every `σ` commuting with the
  left multiplications beside `W`: each block of the conjugate is an opened right action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {K : Type} [Fintype K] [DecidableEq K] {m : Matrix K (K × K) ℂ} {η : Matrix K Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- The block at `(w, w')` of a map of `K ⊗ W`. -/
def besideBlock (σ : Matrix (K × W) (K × W) ℂ) (w w' : W) : Matrix K K ℂ := Matrix.of fun k k' => σ (k, w) (k', w')

/-- The beside blocks of a matrix commuting with the left actions commute with the left actions. -/
theorem besideBlock_comm (σ : Matrix (K × W) (K × W) ℂ)
    (hσ : ∀ a : Matrix K Unit ℂ, (frobeniusLeftAction m a ⊗ₖ (1 : Matrix W W ℂ)) * σ =
      σ * (frobeniusLeftAction m a ⊗ₖ (1 : Matrix W W ℂ))) (w w' : W) (a : Matrix K Unit ℂ) :
    besideBlock σ w w' * frobeniusLeftAction m a = frobeniusLeftAction m a * besideBlock σ w w' := by
  ext k k'
  have e := congrFun (congrFun (hσ a) (k, w)) (k', w')
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [besideBlock, Matrix.mul_apply, Matrix.of_apply]
  rw [← e]

include laws in
/-- The beside blocks of a matrix commuting with the left actions are right multiplications. -/
theorem besideBlock_eq_frobRight (σ : Matrix (K × W) (K × W) ℂ)
    (hσ : ∀ a : Matrix K Unit ℂ, (frobeniusLeftAction m a ⊗ₖ (1 : Matrix W W ℂ)) * σ =
      σ * (frobeniusLeftAction m a ⊗ₖ (1 : Matrix W W ℂ))) (w w' : W) :
    besideBlock σ w w' = frobRight m (frobeniusLeftAction m (besideBlock σ w w' * η) * η) := by
  rw [leftAction_unit laws]
  exact eq_frobRight_of_comm laws _ (besideBlock_comm σ hσ w w')

/-- The passage beside `W`, `c ⊗ 1_W` in the coordinates `X × (K × W) → K × (X × W)`. -/
abbrev besideOf (c : Matrix (X × K) (K × X) ℂ) (W : Type) [Fintype W] [DecidableEq W] :
    Matrix (X × (K × W)) (K × (X × W)) ℂ :=
  (c ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm

/-- The blocks of the conjugate of `1_X ⊗ σ` by the passage beside `W` are conjugates of the blocks of `σ`. -/
theorem besideConj_apply (c : Matrix (X × K) (K × X) ℂ) (σ : Matrix (K × W) (K × W) ℂ) (k k' : K) (x x' : X)
    (w w' : W) :
    ((besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ σ) * besideOf c W) (k, (x, w)) (k', (x', w')) =
      (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ besideBlock σ w w') * c) (k, x) (k', x') := by
  simp only [besideOf, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, besideBlock, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun k₁ _ => ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include laws in
/-- **`f ⊗ 1_W` commutes with the conjugate of `1_X ⊗ σ` by the passage beside `W`** when `f` is natural for the
opened right actions through `c` and `σ` commutes with the left multiplications beside `W`. -/
theorem besideConj_comm (c : Matrix (X × K) (K × X) ℂ) (f : Matrix (K × X) (K × X) ℂ)
    (hf : ∀ t : regularAlg m laws, f * openedRight m η c (t : Matrix K K ℂ) = openedRight m η c t * f)
    (σ : Matrix (K × W) (K × W) ℂ)
    (hσ : ∀ a : Matrix K Unit ℂ, (frobeniusLeftAction m a ⊗ₖ (1 : Matrix W W ℂ)) * σ =
      σ * (frobeniusLeftAction m a ⊗ₖ (1 : Matrix W W ℂ)))
    (F' : Matrix (K × (X × W)) (K × (X × W)) ℂ)
    (hF : ∀ a b, F' a b = f (a.1, a.2.1) (b.1, b.2.1) * (1 : Matrix W W ℂ) a.2.2 b.2.2) :
    F' * ((besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ σ) * besideOf c W) =
      ((besideOf c W)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ σ) * besideOf c W) * F' := by
  have hb : ∀ w w', f * (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ besideBlock σ w w') * c) =
      (cᴴ * ((1 : Matrix X X ℂ) ⊗ₖ besideBlock σ w w') * c) * f := by
    intro w w'
    have e := hf ⟨frobeniusLeftAction m (besideBlock σ w w' * η), frobeniusLeftAction_intertwines _ _ laws.assoc⟩
    unfold openedRight at e
    rw [← besideBlock_eq_frobRight laws σ hσ w w'] at e
    exact e
  ext ⟨k, x, w⟩ ⟨k', x', w'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, hF, besideConj_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e := congrFun (congrFun (hb w w') (k, x)) (k', x')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  exact e

/-- The passage beside `W` is a coisometry when the passage is. -/
theorem besideOf_mul_adj (c : Matrix (X × K) (K × X) ℂ) (hu : c * cᴴ = 1) :
    besideOf c W * (besideOf c W)ᴴ = 1 := by
  unfold besideOf
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

end SymPlGH.Evaluation.Odd.Fine
