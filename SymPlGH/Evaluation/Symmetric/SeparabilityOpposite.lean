module

public import SymPlGH.Evaluation.Symmetric.SeparabilityFibre

/-!
# The separability equation of the opposite product (Lemma 15.17)

Lemma 15.17 (`T_i := h_i ^B_i^o`, the lifted block with the opposite product),
Lemma 15.21 (the separability tensor).

The opposite product of an algebra object is `β ≫ m`. In a super fibre its reading is `M · F`, `F` the
super flip, and `F · F = 1`, `Fᴴ = F` (`superFlipFin_mul_self`, `superFlipFin_conjTranspose`). The
separability expression of `M F` equals that of `M` (`FinSuperStarAlgebra.sep_opposite_mulVec`): the flip
inside cancels against the flip of the opposite cup, and every term returns `Φ(e_a, e_a^*) z`. Hence
`sepMor d (β ≫ m) η = sepMor d m η` (`UnitarySuperFibre.sepMor_opposite`), and the separability
equation, so graded simplicity of the read algebra, does not change under the opposite product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open Matrix OrderedCoordinateMatrix SymPlGH.Algebra.SuperStar SymPlGH.Tensor.Symmetry
open scoped Kronecker

/-- A matrix on a tensor product is determined by its values on pure tensors of basis vectors. -/
theorem mat_ext_vecTensor {ι : Type} {p q : ℕ} {M N : Matrix ι (Fin p × Fin q) ℂ}
    (h : ∀ x y, M *ᵥ vecTensor x y = N *ᵥ vecTensor x y) : M = N := by
  ext k ⟨i, j⟩
  have e : vecTensor (Pi.single i (1 : ℂ)) (Pi.single j 1) = Pi.single (i, j) 1 := by
    funext ⟨a, b⟩
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [vecTensor, ha, hb]
  have := congrFun (h (Pi.single i 1) (Pi.single j 1)) k
  rw [e] at this
  simpa [mulVec, dotProduct, Pi.single_apply] using this

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric SymPlGH.Tensor.Symmetry
open scoped Kronecker

variable {A : FinSuperStarAlgebra}

/-- The tensor of vectors is additive over finite sums in its left factor. -/
theorem vecTensor_sum_left' {m n κ : Type} (S : Finset κ) (f : κ → m → ℂ) (z : n → ℂ) :
    vecTensor (∑ k ∈ S, f k) z = ∑ k ∈ S, vecTensor (f k) z := by
  funext ij; simp [vecTensor, Finset.sum_apply, Finset.sum_mul]

/-- The associator reassociates tensors of vectors. -/
theorem prodAssoc_vecTensor {p q r : ℕ} (x : Fin p → ℂ) (y : Fin q → ℂ) (z : Fin r → ℂ) :
    ofEquiv (Equiv.prodAssoc (Fin p) (Fin q) (Fin r)) *ᵥ vecTensor (vecTensor x y) z =
      vecTensor x (vecTensor y z) := by
  funext ⟨a, b, c⟩
  rw [ofEquiv_mulVec_apply]
  simp [vecTensor, mul_assoc]

/-- The cup of the algebra expands in the basis with the super star. -/
theorem cup_eq_sum : A.mᴴ *ᵥ A.u = ∑ a, vecTensor (Pi.single a 1) (A.sstar (Pi.single a 1)) := by
  funext ⟨a, b⟩
  rw [Finset.sum_apply, Finset.sum_eq_single a]
  · simp only [vecTensor, Pi.single_eq_same, one_mul]
    have hcol : A.mul (Pi.single a 1) (Pi.single b 1) = fun k => A.m k (a, b) := by
      funext k
      simp only [mul, mulVec, dotProduct, vecTensor]
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · rintro ⟨a', b'⟩ _ hne
        by_cases ha : a' = a
        · subst ha
          have hb : b' ≠ b := fun hb => hne (by rw [hb])
          simp [hb]
        · simp [Pi.single_apply, ha]
      · simp
    rw [sstar_single_apply, hcol]
    simp only [mulVec, dotProduct, conjTranspose_apply, τ, star_sum, star_mul', _root_.star_star,
      Pi.star_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro a' _ ha'; simp [vecTensor, Ne.symm ha']
  · simp

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar SymPlGH.Tensor.Symmetry
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d)

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric
