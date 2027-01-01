module

public import SymPlGH.Evaluation.Symmetric.CodeMonodromy
public import SymPlGH.Evaluation.Symmetric.QuadraticRefinement
public import SymPlGH.Literature.CompactOpeningDaggerDuality

/-!
# The balanced grading of a unit component

Lemma 17.16: the double crossing is the bicharacter of the grades, so the twist
`Σ_g q(g) P_g` of a quadratic refinement `q` of `z` is balanced, and the idempotent completion of a
unit component carries the balanced structural grading read by the pointedness theorem.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid

variable {χ : K.ComponentDatum}

attribute [local instance] component_congruence

attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear toComponentMonoidal

/-- The right duals of a unit component, transported from the first opening. -/
@[instance_reducible]
def componentRightRigid : RightRigidCategory (K.Component χ) where
  rightDual X :=
    { rightDual := (toComponent χ).obj (X.asᘁ)
      exact := transportedExactPairing (I := toComponent χ) X.as (X.asᘁ) }

attribute [local instance] componentRightRigid

/-- The left duals of a unit component, by the braiding. -/
@[instance_reducible]
def componentLeftRigid : LeftRigidCategory (K.Component χ) :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

attribute [local instance] componentLeftRigid

variable (G : K.OpenedGrades χ)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

namespace OpenedGrades

/-- A quadratic refinement of the bicharacter of the grades. -/
theorem exists_refinement : ∃ q : G.Γ → ℂ, (∀ g, q g ≠ 0) ∧ q 1 = 1 ∧
    ∀ a b, q (a * b) = G.z a b * q a * q b := by
  obtain ⟨q, ne, one, add⟩ := exists_quadraticRefinement
    (fun g h : Additive G.Γ => G.z (Additive.toMul g) (Additive.toMul h))
    (fun g h => G.z_symm _ _) (fun g h k => G.bichar_left _ _ _) (fun h => G.z_one_left _)
  exact ⟨fun a => q (Additive.ofMul a), fun a => ne _, one, fun a b => add _ _⟩

/-- The chosen refinement. -/
def refinement : G.Γ → ℂ := G.exists_refinement.choose

/-- The refinement of the trivial grade is trivial. -/
theorem refinement_one : G.refinement 1 = 1 := G.exists_refinement.choose_spec.2.1

/-- The refinement of a product `a * b` is `G.z a b` times the product of the refinements of `a`
    and `b`. -/
theorem refinement_mul (a b : G.Γ) :
    G.refinement (a * b) = G.z a b * G.refinement a * G.refinement b :=
  G.exists_refinement.choose_spec.2.2 a b

/-- The twist of the component. -/
def twist : 𝟭 (K.Component χ) ⟶ 𝟭 (K.Component χ) := gradeTwist G.grades G.refinement

/-- The twist of the unit is the identity. -/
theorem twist_unit : G.twist.app (𝟙_ (K.Component χ)) = 𝟙 _ := by
  change ∑ g, G.refinement g • (G.grades.projection g).app _ = _
  rw [Finset.sum_eq_single 1]
  · rw [G.P_unit, ite_eq_left rfl, G.refinement_one, one_smul]
  · intro b _ hb
    rw [G.P_unit, ite_eq_right hb, smul_zero]
  · simp

/-- The twist of the component is balanced. -/
theorem twist_balanced (X Y : K.Component χ) :
    G.twist.app (X ⊗ Y) = ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (G.twist.app X ⊗ₘ G.twist.app Y) :=
  gradeTwist_balanced G.grades G.z G.refinement G.refinement_mul (fun X Y a b => G.block_all X Y a b) X Y

/-- **The balanced structural grading** of the idempotent completion of a unit component
(Lemma 17.16). -/
def balanced :
    letI := IdempotentCompletion.monoidal (C := K.Component χ)
    letI := IdempotentCompletion.braided (C := K.Component χ)
    letI : Linear ℂ (Karoubi (K.Component χ)) := karoubiLinear ℂ
    letI := CompactOpening.karoubi_monoidal_preadditive (C := K.Component χ)
    letI := CompactOpening.karoubi_monoidal_linear (C := K.Component χ)
    letI := IdempotentCompletion.leftRigid (C := K.Component χ)
    G.grades.karoubi.toStructuralGrading.Balanced :=
  karoubiBalancedOfMonodromySum G.grades G.twist G.twist_unit G.twist_balanced G.z G.z_one_left
    G.monodromy_formula

end OpenedGrades

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
