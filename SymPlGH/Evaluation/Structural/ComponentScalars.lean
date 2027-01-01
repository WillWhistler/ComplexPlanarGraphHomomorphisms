module

public import SymPlGH.Evaluation.Structural.OpenedStatements
public import SymPlGH.Evaluation.Symmetric.ScalarNull

/-!
# Scalars on a unit component

See Section 17. In a braided
category a scalar acts on every object in the same way from the left and from the right, so the
scalars on which a set of unit characters vanishes read zero in every context
(`scalarsPass_of_braided`). A scalar `u` of the first opening, read in the extended opening, minus its
value at the character is null there (`scalar₂_sub_value_null`), so on a unit component
`[u] = χ(u) • 1` (`toComponent_scalar`). Every closed arrow of the component is therefore its read
times the identity (`eq_componentRead_smul`); the read is multiplicative, nonnegative on adjoint
squares, and the component dagger is faithful.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger
open scoped ComplexOrder

section Braided

variable {C : Type*} [Category C] [MonoidalCategory C]

variable [BraidedCategory C]

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

end Braided

namespace CodeOpeningData

variable {F₁ : Decision.Spaces.Alphabet Unit} {Φ : Decision.Spaces.TypedFamily F₁}
  {Kin : Structural.CodeOpeningInput Φ.passage} (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal CompactOpening.monoidal_opened_preadditive
  CompactOpening.monoidal_opened_linear openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- The read of a scalar of the first opening at the character of the component. -/
def scalarRead (u : 𝟙_ K.Opened₁ ⟶ 𝟙_ K.Opened₁) : ℂ := χ.char (χ.ext.scalar₂ u)

/-- The read of an adjoint square is real and nonnegative. -/
theorem scalarRead_square {Y : K.Opened₁} (u : 𝟙_ K.Opened₁ ⟶ Y) :
    0 ≤ K.scalarRead χ (u ≫ K.openedDagger.adjoint u) :=
  char_scalar₂_square_nonneg χ u

attribute [local instance] CompactOpening.monoidal_opened_preadditive
  CompactOpening.monoidal_opened_linear Extension.openedMonoidal₂

/-- The second-opening scalar map is additive over differences. -/
theorem scalar₂_sub (u v : 𝟙_ K.Opened₁ ⟶ 𝟙_ K.Opened₁) :
    χ.ext.scalar₂ (u - v) = χ.ext.scalar₂ u - χ.ext.scalar₂ v := by
  unfold Extension.scalar₂; exact map_sub _ u v

/-- The second-opening scalar map is homogeneous. -/
theorem scalar₂_smul (c : ℂ) (u : 𝟙_ K.Opened₁ ⟶ 𝟙_ K.Opened₁) :
    χ.ext.scalar₂ (c • u) = c • χ.ext.scalar₂ u := by
  unfold Extension.scalar₂; exact map_smul _ c u

/-- The second-opening scalar map preserves the identity. -/
theorem scalar₂_id : χ.ext.scalar₂ (𝟙 (𝟙_ K.Opened₁)) = 𝟙 (𝟙_ χ.ext.Opened₂) := by
  unfold Extension.scalar₂
  change CompactOpening.mapHom _ _ (CompactOpening.source (𝟙 _)) = CompactOpening.source (𝟙 _)
  rw [CompactOpening.mapHom_source, CategoryTheory.Functor.map_id]

/-- A scalar of the first opening vanishes on the component exactly when its image is null. -/
theorem toComponent_scalar_eq_zero_iff (u : 𝟙_ K.Opened₁ ⟶ 𝟙_ K.Opened₁) :
    (toComponent χ).map u = 0 ↔
      IsNull ({χ.char} : Set (UnitCharacter χ.ext.openedDagger₂)) (χ.ext.scalar₂ u) := by
  rw [toComponent_map_eq_zero_iff, toExtended_map]
  exact toComponent₂_map_eq_zero_iff χ _

/-- **A scalar of the first opening is its read on the component** (1.6(e2)). -/
theorem toComponent_scalar (u : 𝟙_ K.Opened₁ ⟶ 𝟙_ K.Opened₁) :
    (toComponent χ).map u = K.scalarRead χ u • 𝟙 _ := by
  rw [← sub_eq_zero, ← (toComponent χ).map_id, ← Functor.map_smul, ← Functor.map_sub,
    toComponent_scalar_eq_zero_iff,
    scalar₂_sub, scalar₂_smul, scalar₂_id]
  exact scalar₂_sub_value_null χ u

/-- Scalar multiples of the identity of the unit component determine the scalar. -/
theorem eq_of_smul_id {r r' : ℂ}
    (h : r • 𝟙 ((toComponent χ).obj (𝟙_ K.Opened₁)) = r' • 𝟙 ((toComponent χ).obj (𝟙_ K.Opened₁))) :
    r = r' := by
  rw [← sub_eq_zero, ← sub_smul] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right (component_unit_ne_zero χ))

/-- The scalar reading is additive. -/
theorem scalarRead_add (u v : 𝟙_ K.Opened₁ ⟶ 𝟙_ K.Opened₁) :
    K.scalarRead χ (u + v) = K.scalarRead χ u + K.scalarRead χ v := by
  apply K.eq_of_smul_id χ
  rw [← toComponent_scalar, Functor.map_add, toComponent_scalar, toComponent_scalar, add_smul]

/-- The scalar reading is homogeneous. -/
theorem scalarRead_smul (c : ℂ) (u : 𝟙_ K.Opened₁ ⟶ 𝟙_ K.Opened₁) :
    K.scalarRead χ (c • u) = c * K.scalarRead χ u := by
  apply K.eq_of_smul_id χ
  rw [← toComponent_scalar, Functor.map_smul, toComponent_scalar, smul_smul]

/-- The scalar reading of the identity is `1`. -/
theorem scalarRead_id : K.scalarRead χ (𝟙 _) = 1 := by
  apply K.eq_of_smul_id χ
  rw [← toComponent_scalar, CategoryTheory.Functor.map_id, one_smul]

/-- **The read of a closed arrow on the component**: the character of the image of any
representative. -/
def componentRead (f : 𝟙_ (K.Component χ) ⟶ 𝟙_ (K.Component χ)) : ℂ :=
  K.scalarRead χ (toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := 𝟙_ K.Opened₁) f).choose

/-- The component reading of the image of a scalar is its scalar reading. -/
theorem componentRead_map (u : 𝟙_ K.Opened₁ ⟶ 𝟙_ K.Opened₁) :
    K.componentRead χ ((toComponent χ).map u) = K.scalarRead χ u := by
  unfold componentRead
  set u' := (toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := 𝟙_ K.Opened₁)
    ((toComponent χ).map u)).choose
  have hu : (toComponent χ).map u' = (toComponent χ).map u :=
    (toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := 𝟙_ K.Opened₁)
      ((toComponent χ).map u)).choose_spec
  rw [toComponent_scalar, toComponent_scalar, ← sub_eq_zero, ← sub_smul] at hu
  exact sub_eq_zero.mp ((smul_eq_zero.mp hu).resolve_right (component_unit_ne_zero χ))

/-- **Every closed arrow of the component is a scalar** (1.6(e2)). -/
theorem eq_componentRead_smul (f : 𝟙_ (K.Component χ) ⟶ 𝟙_ (K.Component χ)) :
    f = K.componentRead χ f • 𝟙 _ := by
  obtain ⟨u, rfl⟩ := toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := 𝟙_ K.Opened₁) f
  rw [componentRead_map, toComponent_scalar]
  rfl

/-- The component reading is additive. -/
theorem componentRead_add (f g : 𝟙_ (K.Component χ) ⟶ 𝟙_ (K.Component χ)) :
    K.componentRead χ (f + g) = K.componentRead χ f + K.componentRead χ g := by
  obtain ⟨u, rfl⟩ := toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := 𝟙_ K.Opened₁) f
  obtain ⟨v, rfl⟩ := toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := 𝟙_ K.Opened₁) g
  rw [← Functor.map_add, componentRead_map, componentRead_map, componentRead_map, scalarRead_add]

/-- The component reading is homogeneous. -/
theorem componentRead_smul (c : ℂ) (f : 𝟙_ (K.Component χ) ⟶ 𝟙_ (K.Component χ)) :
    K.componentRead χ (c • f) = c * K.componentRead χ f := by
  obtain ⟨u, rfl⟩ := toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := 𝟙_ K.Opened₁) f
  rw [← Functor.map_smul, componentRead_map, componentRead_map, scalarRead_smul]

/-- The component reading of the identity is `1`. -/
theorem componentRead_id : K.componentRead χ (𝟙 (𝟙_ (K.Component χ))) = 1 := by
  have hid : (𝟙 (𝟙_ (K.Component χ))) = (toComponent χ).map (𝟙 (𝟙_ K.Opened₁)) :=
    ((toComponent χ).map_id _).symm
  rw [hid, componentRead_map, scalarRead_id]

/-- The read of an adjoint square is real and nonnegative. -/
theorem componentRead_square {X : K.Component χ} (f : 𝟙_ (K.Component χ) ⟶ X) :
    0 ≤ K.componentRead χ (f ≫ (K.componentDagger χ).adjoint f) := by
  obtain ⟨u, hu⟩ := toComponent_map_surjective χ (X := 𝟙_ K.Opened₁) (Y := X.as) f
  have e : f ≫ (K.componentDagger χ).adjoint f =
      (toComponent χ).map (u ≫ K.openedDagger.adjoint u) := by
    rw [← hu, Functor.map_comp]
    rfl
  rw [e, componentRead_map]
  exact K.scalarRead_square χ u

attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_extended_additive to_extended_linear toExtendedMonoidal

/-- **The component dagger is faithful.** -/
theorem eq_zero_of_comp_adjoint {X Y : K.Component χ} (f : X ⟶ Y)
    (h : f ≫ (K.componentDagger χ).adjoint f = 0) : f = 0 :=
  kernel_nondegenerate (toExtended χ) K.openedDagger (component₂Dagger χ) (toExtended_adjoint χ)
    (fun g hg => nullQuotient_nondegenerate _ g hg) f h

/-- A state of the component vanishes when the read of its square does. -/
theorem eq_zero_of_componentRead {X : K.Component χ} (f : 𝟙_ (K.Component χ) ⟶ X)
    (h : K.componentRead χ (f ≫ (K.componentDagger χ).adjoint f) = 0) : f = 0 := by
  apply K.eq_zero_of_comp_adjoint χ
  rw [K.eq_componentRead_smul χ (f ≫ _), h, zero_smul]

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
