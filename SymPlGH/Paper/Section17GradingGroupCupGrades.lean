module

public import SymPlGH.Paper.Section17GradingGroup

/-!
# Lemma 17.15(a): the cup and the part of total grade zero

The displays of Lemma 17.15(a) for natural grade projectors `P̂_γ` with the tensor support law
(`GradeProjectors`), in any monoidal preadditive category:

* `GradeProjectors.comp_tensor_eq_zero`: for every map `f` from the unit,
  `f ≫ (P̂_γ ⊗ P̂_γ') = 0` unless `γ γ' = 1` (the first display of eq. (17.cup-grades));
* `GradeProjectors.comp_whiskerRight_eq`: `f ≫ (P̂_γ ▷ Y) = f ≫ (X ◁ P̂_{γ⁻¹})` (the second);
* `GradeProjectors.sum_tensor_inv`: `Σ_γ P̂_γ ⊗ P̂_{γ⁻¹}` is the projection of total grade zero
  of `X ⊗ Y` (the left side of eq. (17.grade-zero)).

`gradingGroup_cup_grades` states them on every unit component, for the grades of Lemma 17.15, at
`η ≫ cp 1` for every number `η` and the vector `cp 1` of two colour wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory MonoidalCategory

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ] (D : GradeProjectors C Γ)

/-- On the unit, the projection of every grade other than the zero grade vanishes. -/
theorem unit_eq_zero {g : Γ} (hg : g ≠ 1) : (D.projection g).app (𝟙_ C) = 0 := by
  have h := D.orthogonal (𝟙_ C) hg
  rwa [D.unit, Category.comp_id] at h

/-- A map from the unit followed by a projection of a grade other than the zero grade vanishes. -/
theorem comp_app_eq_zero {X : C} (f : 𝟙_ C ⟶ X) {g : Γ} (hg : g ≠ 1) :
    f ≫ (D.projection g).app X = 0 := by
  have h := (D.projection g).naturality f
  simp only [Functor.id_map] at h
  rw [h, D.unit_eq_zero hg, Limits.zero_comp]

/-- **The first display of eq. (17.cup-grades)**: `f ≫ (P̂_γ ⊗ P̂_γ') = 0` for every map `f`
from the unit, unless `γ γ' = 1`. -/
theorem comp_tensor_eq_zero {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) {a b : Γ} (hab : a * b ≠ 1) :
    f ≫ ((D.projection a).app X ⊗ₘ (D.projection b).app Y) = 0 := by
  rw [← D.tensor X Y a b, ← Category.assoc]
  exact D.comp_app_eq_zero _ hab

theorem whiskerRight_eq_sum {X : C} (Y : C) (a : Γ) :
    (D.projection a).app X ▷ Y = ∑ b, ((D.projection a).app X ⊗ₘ (D.projection b).app Y) := by
  rw [← CategoryTheory.tensor_sum, D.total Y]
  exact (tensorHom_id _ _).symm

theorem whiskerLeft_eq_sum (X : C) {Y : C} (b : Γ) :
    X ◁ (D.projection b).app Y = ∑ a, ((D.projection a).app X ⊗ₘ (D.projection b).app Y) := by
  rw [← CategoryTheory.sum_tensor, D.total X]
  exact (id_tensorHom _ _).symm

/-- On a map from the unit, the projection of grade `γ` at the first wire is the tensor product of the
projections of grades `γ` and `γ⁻¹`. -/
theorem comp_whiskerRight_eq_tensor {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) (a : Γ) :
    f ≫ ((D.projection a).app X ▷ Y) = f ≫ ((D.projection a).app X ⊗ₘ (D.projection a⁻¹).app Y) := by
  rw [D.whiskerRight_eq_sum, Preadditive.comp_sum, Finset.sum_eq_single a⁻¹]
  · intro b _ hb
    refine D.comp_tensor_eq_zero f fun h => hb ?_
    exact (eq_inv_of_mul_eq_one_right h)
  · simp

/-- On a map from the unit, the projection of grade `γ'` at the second wire is the tensor product of the
projections of grades `γ'⁻¹` and `γ'`. -/
theorem comp_whiskerLeft_eq_tensor {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) (b : Γ) :
    f ≫ (X ◁ (D.projection b).app Y) = f ≫ ((D.projection b⁻¹).app X ⊗ₘ (D.projection b).app Y) := by
  rw [D.whiskerLeft_eq_sum, Preadditive.comp_sum, Finset.sum_eq_single b⁻¹]
  · intro a _ ha
    refine D.comp_tensor_eq_zero f fun h => ha ?_
    exact (eq_inv_of_mul_eq_one_left h)
  · simp

/-- **The second display of eq. (17.cup-grades)**: `f ≫ (P̂_γ ▷ Y) = f ≫ (X ◁ P̂_{γ⁻¹})` for every map
`f` from the unit. -/
theorem comp_whiskerRight_eq {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) (a : Γ) :
    f ≫ ((D.projection a).app X ▷ Y) = f ≫ (X ◁ (D.projection a⁻¹).app Y) := by
  rw [D.comp_whiskerRight_eq_tensor, D.comp_whiskerLeft_eq_tensor, inv_inv]

/-- **The part of total grade zero**: `Σ_γ P̂_γ ⊗ P̂_{γ⁻¹}` is the projection of grade zero of `X ⊗ Y`. -/
theorem sum_tensor_inv (X Y : C) :
    ∑ a, ((D.projection a).app X ⊗ₘ (D.projection a⁻¹).app Y) = (D.projection 1).app (X ⊗ Y) := by
  have e : (D.projection 1).app (X ⊗ Y) =
      ∑ a, ∑ b, ((D.projection a).app X ⊗ₘ (D.projection b).app Y) ≫ (D.projection 1).app (X ⊗ Y) := by
    have h1 : (D.projection 1).app (X ⊗ Y) =
        ((∑ a, (D.projection a).app X) ⊗ₘ (∑ b, (D.projection b).app Y)) ≫ (D.projection 1).app (X ⊗ Y) := by
      rw [D.total X, D.total Y]
      exact ((congrArg (· ≫ (D.projection 1).app (X ⊗ Y)) (id_tensorHom_id X Y)).trans
        (Category.id_comp _)).symm
    refine h1.trans ?_
    rw [CategoryTheory.sum_tensor, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [CategoryTheory.tensor_sum, Preadditive.sum_comp]
  rw [e]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a⁻¹]
  · rw [← D.tensor X Y a a⁻¹, mul_inv_cancel, Category.assoc, D.idempotent]
  · intro b _ hb
    have hab : a * b ≠ 1 := fun h => hb (eq_inv_of_mul_eq_one_right h)
    rw [← D.tensor X Y a b, Category.assoc, D.orthogonal _ hab, Limits.comp_zero]
  · simp

end SymPlGH.CompactOpening.GradeProjectors

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal
  componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **Lemma 17.15(a), eq. (17.cup-grades) and the part of total grade zero**, on every unit component `χ`,
for the opened grades of Lemma 17.15 (`gradingGroup`): for every number `η` (a map of the unit) and the
vector `cp 1` of two colour wires (the unit `1` of the strand followed by the copying tensor),
`(P̂_γ ⊗ P̂_γ')(η cp 1) = 0` unless `γ γ' = 1`, and `(P̂_γ ⊗ 1)(η cp 1) = (1 ⊗ P̂_{γ⁻¹})(η cp 1)`; and
`Σ_γ P̂_γ ⊗ P̂_{γ⁻¹}` is the projection of total grade zero of two colour wires. -/
theorem gradingGroup_cup_grades {x₀ : Fin (copyCoordinates (liftKin L hdiag scale frt)).k}
    (Dr : PhysicalRule (liftKin L hdiag scale frt) _ x₀) (χ : Dr.realization.toData.ComponentDatum)
    (G : Dr.realization.toData.OpenedGrades χ) :
    (∀ (η : 𝟙_ (Dr.realization.toData.Component χ) ⟶ 𝟙_ _) (a b : G.Γ), a * b ≠ 1 →
      (η ≫ Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫
          Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)) ≫
        ((G.grades.projection a).app ((toComponent χ).obj Dr.realization.toData.openedStrand) ⊗ₘ
          (G.grades.projection b).app ((toComponent χ).obj Dr.realization.toData.openedStrand)) = 0) ∧
    (∀ (η : 𝟙_ (Dr.realization.toData.Component χ) ⟶ 𝟙_ _) (a : G.Γ),
      (η ≫ Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫
          Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)) ≫
        ((G.grades.projection a).app ((toComponent χ).obj Dr.realization.toData.openedStrand) ▷
          (toComponent χ).obj Dr.realization.toData.openedStrand) =
      (η ≫ Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫
          Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)) ≫
        ((toComponent χ).obj Dr.realization.toData.openedStrand ◁
          (G.grades.projection a⁻¹).app ((toComponent χ).obj Dr.realization.toData.openedStrand))) ∧
    ∑ a : G.Γ, ((G.grades.projection a).app ((toComponent χ).obj Dr.realization.toData.openedStrand) ⊗ₘ
        (G.grades.projection a⁻¹).app ((toComponent χ).obj Dr.realization.toData.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Dr.realization.toData.openedStrand ⊗
        (toComponent χ).obj Dr.realization.toData.openedStrand) :=
  ⟨fun _ _ _ hab => G.grades.comp_tensor_eq_zero _ hab, fun _ a => G.grades.comp_whiskerRight_eq _ a,
    G.grades.sum_tensor_inv _ _⟩

end SymPlGH.Paper.Section17
