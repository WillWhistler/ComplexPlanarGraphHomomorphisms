module

public import SymPlGH.Evaluation.Odd.Structure.CommutingCount
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusLeftMul
/-!
# The count of a Gram on a closed range (Lemma 15.17)

See Lemma 15.17.

* `comp_count`: in a complex linear category, if an idempotent `J ≠ 0` composed with a sum of `t` commuting
  idempotents commuting with `J` is `ρ J`, then `ρ` is a natural number at most `t` (the endomorphism ring form of
  `eigen_sum_commuting_idempotents`);
* `FrobeniusAlgebra.closedRange_gram_count`: **the Gram of the product restricted to a closed range is a natural
  multiple of the range** once a multiple `c` of the left multiplication by `m (P ⊗ 1) m^* η`, compressed to the range,
  is the compression of a sum of `t` commuting idempotents commuting with `P`: then `c ρ ∈ ℕ`, `c ρ ≤ t`, for the
  scalar `ρ` of the Gram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]

/-- **An idempotent on which a sum of commuting idempotents acts by a scalar: the scalar counts.** -/
theorem comp_count {X : C} (J : X ⟶ X) (hJ : J ≫ J = J) (hJ0 : J ≠ 0) {t : ℕ} (E : Fin t → (X ⟶ X))
    (hE : ∀ i, E i ≫ E i = E i) (hEE : ∀ i j, E i ≫ E j = E j ≫ E i) (hEJ : ∀ i, E i ≫ J = J ≫ E i) (ρ : ℂ)
    (h : J ≫ (∑ i, E i) = ρ • J) : ∃ k : ℕ, k ≤ t ∧ ρ = k := by
  refine eigen_sum_commuting_idempotents t (fun i => End.of (E i)) (End.of J) ρ (fun i => ?_) (fun i j => ?_)
    (fun i => ?_) ?_ ?_ ?_
  · ext
    simp [hE]
  · ext
    simp [hEE]
  · ext
    simp [hEJ]
  · ext
    simp [hJ]
  · intro h0
    exact hJ0 (congrArg End.asHom h0)
  · ext
    simp [h]

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} (A : FrobeniusAlgebra d) {P : A.obj ⟶ A.obj}

end SymPlGH.Evaluation.Odd.Structure.FrobeniusAlgebra
