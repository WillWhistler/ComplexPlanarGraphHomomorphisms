module

public import SymPlGH.Evaluation.Symmetric.ScalarNull
public import SymPlGH.Evaluation.Symmetric.UnitStateRows
public import SymPlGH.Evaluation.Symmetric.CodeBalanced

/-!
# Source inputs of a unit component

See Section 17. On a unit component of the first opening:
the unit is scalar-simple, every scalar being its character value up to a null arrow
(`component_unit_scalarSimple`); the braiding is unitary, the opened braiding being the inclusion
of the unitary braiding of the ranges (`component_braiding_unitary`); squares map to squares and
every arrow has an algebraic square bound, inherited from the first opening
(`component_squareBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open scoped ComplexOrder

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal

section Generic

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S] [Preadditive S]
  [Linear ℂ S] [RightRigidCategory S]
  {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {dS : SymPlGH.MonoidalDagger S} {d : SymPlGH.MonoidalDagger C}
  (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.Braided]
  (Kf : DaggerFibre dS d (centralImage J) F)
  (pu : ∀ (A : S) (Z : C), d.adjoint (centralPassage J A Z).hom = (centralPassage J A Z).inv)
  (hfwd : ∀ A Z, (centralPassage J A Z).hom = (β_ ((centralImage J).obj A) Z).hom)
  (hrev : ∀ A Z, (centralPassage J A Z).inv = (β_ Z ((centralImage J).obj A)).hom)

/-- With a unitary ambient braiding, the braiding of an opening is unitary. -/
theorem openedBraiding_unitary (hu : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (X Y : Opened (centralImage J) F) :
    letI := monoidalOpened J F
    letI := braidedOpened J F hfwd hrev
    (daggerMonoidalOpened Kf pu).adjoint (β_ X Y).hom = (β_ X Y).inv := by
  let _ := monoidalOpened J F
  let _ := braidedOpened J F hfwd hrev
  change Kf.daggerOpened.adjoint (source (β_ (show C from X) (show C from Y)).hom) =
    source (β_ (show C from X) (show C from Y)).inv
  rw [Kf.daggerOpened_source]
  exact congrArg source (hu _ _)

end Generic

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  to_component_additive to_component_linear toComponentMonoidal

/-- A scalar of the first opening is its character value in a unit component. -/
theorem component_scalar_eq (u : 𝟙_ K.Opened₁ ⟶ 𝟙_ K.Opened₁) :
    (toComponent χ).map u = χ.char (χ.ext.scalar₂ u) • 𝟙 _ := by
  have h : (toComponent χ).map (u - χ.char (χ.ext.scalar₂ u) • 𝟙 (𝟙_ K.Opened₁)) = 0 := by
    rw [toComponent_map_eq_zero_iff, toExtended_map, Functor.map_sub, Functor.map_smul,
      CategoryTheory.Functor.map_id]
    exact (toComponent₂_map_eq_zero_iff χ _).mpr (scalar₂_sub_value_null χ u)
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id, sub_eq_zero] at h
  exact h

/-- **The unit of a unit component is scalar-simple.** -/
theorem component_unit_scalarSimple : ScalarSimple (𝟙_ (K.Component χ)) where
  id_ne_zero := component_unit_ne_zero χ
  scalar f := by
    obtain ⟨u, rfl⟩ := toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := 𝟙_ K.Opened₁) f
    exact ⟨_, component_scalar_eq χ u⟩

omit χ in
/-- The braiding of the first opening is unitary. -/
theorem opened_braiding_unitary (X Y : K.Opened₁) :
    K.openedDagger.adjoint (β_ X Y).hom = (β_ X Y).inv :=
  openedBraiding_unitary K.J K.fib K.daggerFibre K.passage_unitary K.passage_forward K.passage_reverse
    Φ.range_braiding_unitary X Y

/-- **The braiding of a unit component is unitary.** -/
theorem component_braiding_unitary (X Y : K.Opened₁) :
    (componentDagger' χ).adjoint (β_ ((toComponent χ).obj X) ((toComponent χ).obj Y)).hom =
      (β_ ((toComponent χ).obj X) ((toComponent χ).obj Y)).inv :=
  (componentDagger'_map χ (β_ X Y).hom).trans
    (congrArg (toComponent χ).map (opened_braiding_unitary X Y))

section Rows

/-- The coefficient of a scalar of a unit component. -/
def componentCoeff (a : 𝟙_ (K.Component χ) ⟶ 𝟙_ (K.Component χ)) : ℂ :=
  Classical.choose ((component_unit_scalarSimple χ).scalar a)

/-- Every scalar of the unit component is its coefficient times the identity. -/
theorem componentCoeff_spec (a : 𝟙_ (K.Component χ) ⟶ 𝟙_ (K.Component χ)) :
    a = componentCoeff χ a • 𝟙 _ :=
  Classical.choose_spec ((component_unit_scalarSimple χ).scalar a)

/-- The coefficient of `c` times the identity is `c`. -/
theorem componentCoeff_eq {a : 𝟙_ (K.Component χ) ⟶ 𝟙_ (K.Component χ)} {c : ℂ}
    (h : a = c • 𝟙 _) : componentCoeff χ a = c :=
  smul_left_injective ℂ (component_unit_ne_zero χ) ((componentCoeff_spec χ a).symm.trans h)

/-- The coefficient map of the scalars of a unit component. -/
def componentCoeffLinear : (𝟙_ (K.Component χ) ⟶ 𝟙_ (K.Component χ)) →ₗ[ℂ] ℂ where
  toFun := componentCoeff χ
  map_add' a b := componentCoeff_eq χ (by
    rw [add_smul, ← componentCoeff_spec, ← componentCoeff_spec])
  map_smul' c a := componentCoeff_eq χ (by
    rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← componentCoeff_spec])

set_option maxHeartbeats 1000000 in
/-- The coefficient of a square out of the unit is nonnegative. -/
theorem component_square_nonneg {Y : K.Opened₁}
    (g : 𝟙_ (K.Component χ) ⟶ (toComponent χ).obj Y) :
    0 ≤ (componentCoeff χ (g ≫ (componentDagger' χ).adjoint g)).re := by
  obtain ⟨g', rfl⟩ := toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := Y) g
  have key : componentCoeff χ ((toComponent χ).map g' ≫ (componentDagger' χ).adjoint
      ((toComponent χ).map g')) = χ.char (χ.ext.scalar₂ (g' ≫ K.openedDagger.adjoint g')) :=
    componentCoeff_eq χ ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (component_scalar_eq χ _))
  rw [key]
  exact (Complex.nonneg_iff.mp (char_scalar₂_square_nonneg χ g')).1

attribute [local instance] componentRightRigid extended_congruence nullRel_whiskerStable
  component₂Preadditive component₂Linear component₂Monoidal component₂MonoidalPreadditive
  component₂MonoidalLinear to_extended_additive to_extended_linear toExtendedMonoidal

/-- **The faithful state on the scalars of a unit component**: the coefficient, nonnegative on
squares since a square of the first opening has nonnegative character value, and faithful since
the component is nondegenerate. -/
def componentUnitState : UnitState (componentDagger' χ) where
  toLinear := componentCoeffLinear χ
  hermitian a := by
    change componentCoeff χ _ = star (componentCoeff χ a)
    refine componentCoeff_eq χ ?_
    conv_lhs => rw [componentCoeff_spec χ a]
    rw [map_smulₛₗ, (componentDagger' χ).adjoint_id]
    rfl
  positive {Z} g := component_square_nonneg χ (Y := Z.as) g
  faithful {Z} g h := by
    change componentCoeff χ _ = 0 at h
    have hsq : g ≫ (componentDagger' χ).adjoint g = 0 := by
      rw [componentCoeff_spec χ (g ≫ _), h, zero_smul]
    exact kernel_nondegenerate (toExtended χ) K.openedDagger (component₂Dagger χ)
      (toExtended_adjoint χ) (fun f hf => nullQuotient_nondegenerate _ f hf) g hsq

/-- **Row states of a unit component** at every object. -/
def componentRows (X : K.Component χ) : (componentDagger' χ).toComplexDagger.RowState X :=
  rowOfUnitState (componentUnitState χ) X

end Rows

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
