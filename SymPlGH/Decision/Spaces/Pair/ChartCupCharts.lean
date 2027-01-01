module

public import SymPlGH.Decision.Spaces.Pair.ChartCupInvariant

/-!
# The Frobenius cups along charts, and central cuts are invariant for them (Section 15)

Section 15 (`C := S Sᵛ`, the chart of the fine host onto the pad, the pad in `W Wᵛ`),
Lemma 15.17.

For the Frobenius cups `U ≫ M^*`:

* `adjoint_tensorHom_dagger`: the adjoint of a tensor of maps is the tensor of the adjoints;
* `cupInvariant_central`: **a self-adjoint idempotent passing the product on both factors is invariant for the cup**;
* `cup_comp_adjoint_tensor_of_mul`: a multiplicative map `j` carrying the unit of `B` to that of `A` by its adjoint
  pulls the cup of `B` back to the cup of `A`, `c_B (j^* ⊗ j^*) = c_A`;
* `adjoint_mul_comp_of_coiso`, `cup_comp_tensor_of_coiso`: **a multiplicative chart `χ` onto `B` (`χ^* χ = 1`) with
  initial projection `E` passing the product is comultiplicative**, `M^* (χ ⊗ χ) = χ N^*`, and carries the cup of its
  source to the cup of `B` when it carries the units.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- The adjoint of a tensor of maps is the tensor of the adjoints. -/
theorem adjoint_tensorHom_dagger {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    ← MonoidalCategory.tensorHom_def']

/-- **A multiplicative map whose adjoint carries the units pulls the cup back**: for `j : A → B` with
`(j ⊗ j) N = M j` and `V_B j^* = V_A`, `(V_B N^*) (j^* ⊗ j^*) = V_A M^*`. -/
theorem cup_comp_adjoint_tensor_of_mul {A B : C} {M : A ⊗ A ⟶ A} {N : B ⊗ B ⟶ B} {VA : 𝟙_ C ⟶ A}
    {VB : 𝟙_ C ⟶ B} {j : A ⟶ B} (hmul : (j ⊗ₘ j) ≫ N = M ≫ j) (hu : VB ≫ d.adjoint j = VA) :
    (VB ≫ d.adjoint N) ≫ (d.adjoint j ⊗ₘ d.adjoint j) = VA ≫ d.adjoint M := by
  have h := congrArg d.adjoint hmul
  rw [d.adjoint_comp, d.adjoint_comp, adjoint_tensorHom_dagger] at h
  rw [Category.assoc, h, ← Category.assoc, hu]

/-- **A multiplicative chart onto `B` with initial projection passing the product is comultiplicative**: for
`χ : A → B` with `(χ ⊗ χ) N = M χ`, `χ^* χ = 1`, `χ χ^* = E`, `E χ = χ`, `E` self-adjoint and `M E = (E ⊗ E) M`,
`M^* (χ ⊗ χ) = χ N^*`. -/
theorem adjoint_mul_comp_of_coiso {A B : C} {M : A ⊗ A ⟶ A} {N : B ⊗ B ⟶ B} {χ : A ⟶ B} {E : A ⟶ A}
    (hmul : (χ ⊗ₘ χ) ≫ N = M ≫ χ) (hco : d.adjoint χ ≫ χ = 𝟙 B) (hiso : χ ≫ d.adjoint χ = E)
    (hEχ : E ≫ χ = χ) (hEa : d.adjoint E = E) (hME : M ≫ E = (E ⊗ₘ E) ≫ M) :
    d.adjoint M ≫ (χ ⊗ₘ χ) = χ ≫ d.adjoint N := by
  have hχE : d.adjoint χ ≫ E = d.adjoint χ := by
    have h := congrArg d.adjoint hEχ
    rw [d.adjoint_comp, hEa] at h
    exact h
  have k : N ≫ d.adjoint χ = (d.adjoint χ ⊗ₘ d.adjoint χ) ≫ M := by
    calc N ≫ d.adjoint χ = ((d.adjoint χ ⊗ₘ d.adjoint χ) ≫ (χ ⊗ₘ χ) ≫ N) ≫ d.adjoint χ := by
          rw [← Category.assoc (d.adjoint χ ⊗ₘ d.adjoint χ), MonoidalCategory.tensorHom_comp_tensorHom, hco,
            MonoidalCategory.id_tensorHom_id, Category.id_comp]
      _ = (d.adjoint χ ⊗ₘ d.adjoint χ) ≫ M ≫ E := by
          rw [hmul, Category.assoc, Category.assoc, hiso]
      _ = (d.adjoint χ ⊗ₘ d.adjoint χ) ≫ M := by
          rw [hME, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hχE]
  have h := congrArg d.adjoint k
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, adjoint_tensorHom_dagger, d.adjoint_adjoint] at h
  exact h.symm

/-- **A comultiplicative chart carrying the units carries the cups**: `(V_A M^*) (χ ⊗ χ) = V_B N^*`. -/
theorem cup_comp_tensor_of_coiso {A B : C} {M : A ⊗ A ⟶ A} {N : B ⊗ B ⟶ B} {VA : 𝟙_ C ⟶ A} {VB : 𝟙_ C ⟶ B}
    {χ : A ⟶ B} {E : A ⟶ A} (hmul : (χ ⊗ₘ χ) ≫ N = M ≫ χ) (hco : d.adjoint χ ≫ χ = 𝟙 B)
    (hiso : χ ≫ d.adjoint χ = E) (hEχ : E ≫ χ = χ) (hEa : d.adjoint E = E) (hME : M ≫ E = (E ⊗ₘ E) ≫ M)
    (hu : VA ≫ χ = VB) :
    (VA ≫ d.adjoint M) ≫ (χ ⊗ₘ χ) = VB ≫ d.adjoint N := by
  rw [Category.assoc, adjoint_mul_comp_of_coiso d hmul hco hiso hEχ hEa hME, ← Category.assoc, hu]

end SymPlGH.Decision.Spaces.Pair
