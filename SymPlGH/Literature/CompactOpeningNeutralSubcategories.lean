module

public import SymPlGH.Literature.CompactOpeningGradeProjectors
public import SymPlGH.Literature.NeutralTensorWordResolution
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The full neutral and even neutral subcategories

The grade projector and the balanced twist select the objects of the
two full subcategories. Each inherits finite sums, idempotent splitting,
rigidity and symmetry from the structural category.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory Limits MonoidalCategory

universe u v w

section FullSubcategory

variable {C : Type u} [Category.{v} C] [Preadditive C]

omit [Preadditive C] in
theorem fixed_of_retract (p : 𝟭 C ⟶ 𝟭 C) {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X)
    (split : i ≫ r = 𝟙 X) (fixed : p.app Y = 𝟙 Y) : p.app X = 𝟙 X := by
  let px : X ⟶ X := p.app X
  have natural := p.naturality i
  change i ≫ p.app Y = px ≫ i at natural
  rw [fixed, Category.comp_id] at natural
  have eq := congrArg (fun f : X ⟶ Y => f ≫ r) natural.symm
  rw [Category.assoc, split, Category.comp_id px] at eq
  exact eq

theorem fixed_biproduct [HasFiniteBiproducts C] (p : 𝟭 C ⟶ 𝟭 C) {n : ℕ}
    (X : Fin n → C) (fixed : ∀ i, p.app (X i) = 𝟙 (X i)) : p.app (⨁ X) = 𝟙 (⨁ X) := by
  apply biproduct.hom_ext' (f := X)
  intro i
  have natural := p.naturality (biproduct.ι X i)
  change biproduct.ι X i ≫ p.app (⨁ X) = p.app (X i) ≫ biproduct.ι X i at natural
  rw [fixed i] at natural
  exact (natural.trans (Category.id_comp (biproduct.ι X i))).trans (Category.comp_id (biproduct.ι X i)).symm

theorem hasFiniteBiproducts_of_closed (P : ObjectProperty C) [HasFiniteBiproducts C]
    (closed : ∀ {n} (X : Fin n → P.FullSubcategory), P (⨁ (P.ι.obj ∘ X))) :
    HasFiniteBiproducts P.FullSubcategory := by
  constructor
  intro n
  constructor
  intro X
  let label := P.ι.obj ∘ X
  let B : Bicone X :=
    { pt := ⟨⨁ label, closed X⟩
      π := fun j => ObjectProperty.homMk (biproduct.π label j)
      ι := fun j => ObjectProperty.homMk (biproduct.ι label j)
      ι_π := fun j k => by
        by_cases eq : j = k
        · subst k
          rw [dite_eq_left rfl]
          exact P.ι.map_injective (biproduct.ι_π_self label j)
        · rw [dite_eq_right eq]
          exact P.ι.map_injective (biproduct.ι_π_ne label eq) }
  exact hasBiproduct_of_total B (P.ι.map_injective (by
    rw [P.ι.map_sum, P.ι.map_id]
    exact biproduct.total))

omit [Preadditive C] in
theorem idempotentComplete_of_retracts (P : ObjectProperty C) [IsIdempotentComplete C]
    (closed : ∀ {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X → P Y → P X) :
    IsIdempotentComplete P.FullSubcategory := by
  constructor
  intro X e idempotent
  obtain ⟨Y, i, r, split, form⟩ := IsIdempotentComplete.idempotents_split X.obj (P.ι.map e)
    (by rw [← P.ι.map_comp, idempotent])
  let U : P.FullSubcategory := ⟨Y, closed i r split X.property⟩
  exact ⟨U, ObjectProperty.homMk i, ObjectProperty.homMk r,
    P.ι.map_injective split, P.ι.map_injective form⟩

variable [MonoidalCategory C] [LeftRigidCategory C]

@[instance_reducible]
def fullSubcategoryLeftRigid (P : ObjectProperty C) [P.IsMonoidal]
    (closed : ∀ X, P X → P (ᘁ X)) : LeftRigidCategory P.FullSubcategory where
  leftDual X :=
    { leftDual := ⟨ᘁ X.obj, closed X.obj X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ (ᘁ X.obj) X.obj)
          evaluation' := ObjectProperty.homMk (ε_ (ᘁ X.obj) X.obj)
          coevaluation_evaluation' := P.ι.map_injective ExactPairing.coevaluation_evaluation'
          evaluation_coevaluation' := P.ι.map_injective ExactPairing.evaluation_coevaluation' } }

end FullSubcategory

section FullSubcategoryDagger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- A full monoidal subcategory inherits the literal dagger. -/
def _root_.SymPlGH.MonoidalDagger.fullSubcategory (d : MonoidalDagger C) (P : ObjectProperty C)
    [P.IsMonoidal] : MonoidalDagger P.FullSubcategory where
  adjoint :=
    { toFun := fun f => ObjectProperty.homMk (d.adjoint f.hom)
      map_add' := fun f g => P.ι.map_injective (map_add d.adjoint f.hom g.hom)
      map_smul' := fun z f => P.ι.map_injective (map_smulₛₗ d.adjoint z f.hom) }
  adjoint_adjoint f := P.ι.map_injective (d.adjoint_adjoint f.hom)
  adjoint_comp f g := P.ι.map_injective (d.adjoint_comp f.hom g.hom)
  adjoint_id X := P.ι.map_injective (d.adjoint_id X.obj)
  adjoint_whiskerLeft X {_Y _Z} f := P.ι.map_injective (d.adjoint_whiskerLeft X.obj f.hom)
  adjoint_whiskerRight f X := P.ι.map_injective (d.adjoint_whiskerRight f.hom X.obj)
  adjoint_associator X Y Z := P.ι.map_injective (d.adjoint_associator X.obj Y.obj Z.obj)
  adjoint_leftUnitor X := P.ι.map_injective (d.adjoint_leftUnitor X.obj)
  adjoint_rightUnitor X := P.ι.map_injective (d.adjoint_rightUnitor X.obj)

end FullSubcategoryDagger

namespace GradeProjectors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (G : GradeProjectors C Γ)

/-- The neutral structural sector is a full subcategory. -/
def neutralProperty : ObjectProperty C := fun X => G.Homogeneous X 1

/-- The property `G.neutralProperty` contains the unit and is closed under the tensor product. -/
instance neutral_monoidal : G.neutralProperty.IsMonoidal where
  prop_unit := G.unit
  prop_tensor X Y hX hY := by
    change G.Homogeneous (X ⊗ Y) 1
    simpa only [mul_one] using G.tensor_homogeneous hX hY

/-- The full neutral structural category. -/
abbrev Neutral := G.neutralProperty.FullSubcategory

/-- `G.Neutral` has finite biproducts. -/
instance neutral_hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts G.Neutral :=
  hasFiniteBiproducts_of_closed G.neutralProperty (fun X =>
    fixed_biproduct (G.projection 1) _ (fun j => (X j).property))

/-- `G.Neutral` is idempotent complete. -/
instance neutral_isIdempotentComplete : IsIdempotentComplete G.Neutral :=
  idempotentComplete_of_retracts G.neutralProperty (fun i r hi hY => G.retract i r hi hY)

/-- `G.Neutral` is left rigid: every object has a left dual. -/
instance neutral_leftRigid : LeftRigidCategory G.Neutral :=
  fullSubcategoryLeftRigid G.neutralProperty (fun X h => by
    change G.Homogeneous (ᘁ X) 1
    simpa only [inv_one] using G.leftDual_homogeneous h)

/-- `G.Neutral` is rigid: every object has left and right duals. -/
instance neutral_rigid : RigidCategory G.Neutral := BraidedCategory.rigidCategoryOfLeftRigidCategory

variable (T : G.toStructuralGrading.Balanced)

/-- The neutral block is symmetric with its inherited braiding. -/
@[instance_reducible]
def neutralSymmetric : SymmetricCategory G.Neutral where
  symmetry X Y := G.neutralProperty.ι.map_injective (T.neutral_transparent G.toStructuralGrading X.property Y.obj)

/-- The even part is selected by the positive twist eigenspace in the
neutral block. Its maps are the actual structural arrows. -/
def evenProperty : ObjectProperty C := fun X => G.Homogeneous X 1 ∧ T.twist.app X = 𝟙 X

/-- The property `G.evenProperty T` contains the unit and is closed under the tensor product. -/
instance even_monoidal : (G.evenProperty T).IsMonoidal where
  prop_unit := ⟨G.unit, T.twist_unit⟩
  prop_tensor X Y hX hY := by
    refine ⟨by simpa only [mul_one] using G.tensor_homogeneous hX.1 hY.1, ?_⟩
    rw [T.tensor_twist, T.neutral_transparent G.toStructuralGrading hX.1, Category.id_comp, hX.2, hY.2]
    exact id_tensorHom_id (X₁ := X) (X₂ := Y)

/-- The full even neutral structural category. -/
abbrev Even := (G.evenProperty T).FullSubcategory

/-- `G.Even T` has finite biproducts. -/
instance even_hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (G.Even T) :=
  hasFiniteBiproducts_of_closed (G.evenProperty T) (fun X =>
    ⟨fixed_biproduct (G.projection 1) _ (fun j => (X j).property.1),
      fixed_biproduct T.twist _ (fun j => (X j).property.2)⟩)

/-- `G.Even T` is idempotent complete. -/
instance even_isIdempotentComplete : IsIdempotentComplete (G.Even T) :=
  idempotentComplete_of_retracts (G.evenProperty T) (fun i r hi hY =>
    ⟨G.retract i r hi hY.1, fixed_of_retract T.twist i r hi hY.2⟩)

/-- The dual of a neutral even object is even, by naturality on its cup. -/
theorem leftDual_even {X : C} (h : G.evenProperty T X) : G.evenProperty T (ᘁ X) := by
  let U : C := ᘁ X
  have grade : G.Homogeneous U 1 := by simpa only [inv_one] using G.leftDual_homogeneous h.1
  let u : U ⟶ U := T.twist.app U
  have tensor : T.twist.app (U ⊗ X) = u ▷ X := by
    rw [T.tensor_twist, T.neutral_transparent G.toStructuralGrading grade, Category.id_comp, h.2]
    exact tensorHom_id _ _
  have natural := T.twist.naturality (η_ U X)
  change η_ U X ≫ T.twist.app (U ⊗ X) = T.twist.app (𝟙_ C) ≫ η_ U X at natural
  first | rw [tensor, T.twist_unit] at natural | (rw [tensor] at natural; dsimp only at natural; rw [T.twist_unit] at natural)
  have read := congrArg (unitPairHomLeft X U) (natural.trans (Category.id_comp (η_ U X)))
  rw [unitPairHomLeft_coevaluation] at read
  change (λ_ U).inv ≫ (tensorRightHomEquiv (𝟙_ C) U X U).symm (η_ U X ≫ u ▷ X) = 𝟙 U at read
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.inv_hom_id_assoc] at read
  exact ⟨grade, read⟩

/-- `G.Even T` is left rigid: every object has a left dual. -/
instance even_leftRigid : LeftRigidCategory (G.Even T) :=
  fullSubcategoryLeftRigid (G.evenProperty T) (fun _ h => G.leftDual_even T h)

/-- `G.Even T` is rigid: every object has left and right duals. -/
instance even_rigid : RigidCategory (G.Even T) := BraidedCategory.rigidCategoryOfLeftRigidCategory

/-- The symmetric braiding on `G.Even T`. -/
instance even_symmetric : SymmetricCategory (G.Even T) where
  symmetry X Y := (G.evenProperty T).ι.map_injective
    (T.neutral_transparent G.toStructuralGrading X.property.1 Y.obj)

/-- The inclusion used to pass from the neutral block to its even part. -/
abbrev evenToNeutral : G.Even T ⥤ G.Neutral := ObjectProperty.ιOfLE (fun _ h => by exact h.1)

/-- `G.evenToNeutral T` is a monoidal functor. -/
instance evenToNeutral_monoidal : (G.evenToNeutral T).Monoidal :=
  ObjectProperty.instMonoidalFullSubcategoryιOfLE (P := G.evenProperty T) (P' := G.neutralProperty)
    (fun _ h => by exact h.1)

/-- `G.evenToNeutral T` is a full functor. -/
instance evenToNeutral_full : (G.evenToNeutral T).Full :=
  ObjectProperty.full_ιOfLE (P := G.evenProperty T) (P' := G.neutralProperty) (fun _ h => by exact h.1)

/-- `G.evenToNeutral T` is a faithful functor. -/
instance evenToNeutral_faithful : (G.evenToNeutral T).Faithful :=
  ObjectProperty.faithful_ιOfLE (P := G.evenProperty T) (P' := G.neutralProperty) (fun _ h => by exact h.1)

/-- `G.evenToNeutral T` is an additive functor. -/
instance evenToNeutral_additive : (G.evenToNeutral T).Additive where
  map_add := by intros; rfl

end GradeProjectors

end SymPlGH.CompactOpening
