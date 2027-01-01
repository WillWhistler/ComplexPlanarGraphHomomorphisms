module

public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
/-!
# Strong fusion from the projected split traces

The adjacent operator marginal counts the labels in each row.
The vanishing projected splits detect their supports. Multiplying
the marginal by the selected projection then determines the split
Gram and its normalization.
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory MonoidalCategory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {X Y : C} (D : MonoidalDagger C)

/-- A row marginal and the vanishing off-output splits determine
strong fusion when each existing site projection is nonzero. -/
theorem strongFusion_of_marginal
    (P : ι → (X ⟶ X)) (split : ι → ι → (X ⟶ Y)) (out : ι → ι → ι)
    (partition : ∑ a, P a = 𝟙 X) (nonzero : ∀ c, P c ≠ 0)
    (scale : ℂ) (scaleLive : scale ≠ 0)
    (rowMarginal : ∀ a, (∑ b, split a b ≫ D.adjoint (split a b)) = scale • 𝟙 X)
    (offSplit : ∀ a b c, c ≠ out a b → P c ≫ split a b = 0) :
    (∀ a, Function.Bijective (out a)) ∧
    (∀ a b, P (out a b) ≫ split a b = split a b) ∧
    ∀ a b, split a b ≫ D.adjoint (split a b) = scale • P (out a b) := by
  let gram (a b : ι) := split a b ≫ D.adjoint (split a b)
  have off (a b c : ι) (bad : c ≠ out a b) : P c ≫ gram a b = 0 := by
    change P c ≫ split a b ≫ D.adjoint (split a b) = 0
    rw [← Category.assoc, offSplit a b c bad, Limits.zero_comp]
  have rows (a : ι) : Function.Bijective (out a) := by
    apply Finite.surjective_iff_bijective.mp
    intro c
    by_contra! missed
    have zero : (∑ b, P c ≫ gram a b) = 0 := by
      simp only [fun b => off a b c (Ne.symm (missed b)), Finset.sum_const_zero]
    rw [← Preadditive.comp_sum, show (∑ b, gram a b) = _ from rowMarginal a,
      Linear.comp_smul, Category.comp_id] at zero
    exact (nonzero c) ((smul_eq_zero.mp zero).resolve_left scaleLive)
  have onSplit (a b : ι) : P (out a b) ≫ split a b = split a b := by
    have one : (∑ c, P c ≫ split a b) = P (out a b) ≫ split a b := by
      apply Finset.sum_eq_single (out a b)
      · intro c _ different
        exact offSplit a b c different
      · intro outside
        exact (outside (Finset.mem_univ _)).elim
    rw [← Preadditive.sum_comp, partition, Category.id_comp] at one
    exact one.symm
  refine ⟨rows, onSplit, fun a b => ?_⟩
  have on : P (out a b) ≫ gram a b = gram a b := by
    change P (out a b) ≫ split a b ≫ D.adjoint (split a b) = _
    rw [← Category.assoc, onSplit a b]
  have one : (∑ j, P (out a b) ≫ gram a j) = P (out a b) ≫ gram a b := by
    apply Finset.sum_eq_single b
    · intro j _ different
      apply off
      intro same
      exact different ((rows a).injective same.symm)
    · intro outside
      exact (outside (Finset.mem_univ _)).elim
  change gram a b = _
  calc
    _ = P (out a b) ≫ gram a b := on.symm
    _ = ∑ j, P (out a b) ≫ gram a j := one.symm
    _ = _ := by
      rw [← Preadditive.comp_sum, show (∑ j, gram a j) = scale • 𝟙 X from rowMarginal a,
        Linear.comp_smul, Category.comp_id]

variable (trace : (X ⟶ X) →ₗ[ℂ] ℂ)

end SymPlGH
