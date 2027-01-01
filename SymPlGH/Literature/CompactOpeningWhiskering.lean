module

public import SymPlGH.Literature.CompactOpeningComposition
public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Tensor operations on representatives of the compact opening

The left whisker routes the sector leg past the new object by the
central half-braiding. Both whiskers descend along the coend relations.
The tensor arrow is their composite in the algebraic opening.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} {F : S ⥤ ModuleCat.{0} ℂ} {X Y : C}

/-- Right whiskering of a coefficient by `Z`. -/
def rightCoefficient (Z : C) {A : S} (s : I.obj A ⊗ X ⟶ Y) :
    I.obj A ⊗ (X ⊗ Z) ⟶ Y ⊗ Z :=
  (α_ (I.obj A) X Z).inv ≫ (s ▷ Z)

noncomputable def rightFamily (Z : C) (A : S) :
    (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ] (F.obj A) →ₗ[ℂ] Hom I F (X ⊗ Z) (Y ⊗ Z) :=
  LinearMap.mk₂ ℂ (fun s x => of A (rightCoefficient Z s) x)
    (by intros; simp [rightCoefficient, of_add_left, Preadditive.comp_add])
    (by intros; simp [rightCoefficient, of_smul_left])
    (fun s => of_add_right A (rightCoefficient Z s)) (fun c s => of_smul_right A c (rightCoefficient Z s))

theorem rightFamily_balance (Z : C) {A B : S} (a : A ⟶ B)
    (s : I.obj B ⊗ X ⟶ Y) (x : F.obj A) :
    rightFamily Z A ((I.map a ▷ X) ≫ s) x = rightFamily Z B s (F.map a x) := by
  simp only [rightFamily, LinearMap.mk₂_apply, rightCoefficient, comp_whiskerRight]
  rw [← associator_inv_naturality_left_assoc, of_balance]

/-- Right whiskering of a compact-opening arrow by an ambient object. -/
noncomputable def rightWhisker (Z : C) : Hom I F X Y →ₗ[ℂ] Hom I F (X ⊗ Z) (Y ⊗ Z) :=
  lift (rightFamily Z) (rightFamily_balance Z)

/-- Right whiskering a pure arrow whiskers its source map after the associator. -/
@[simp]
theorem rightWhisker_of (Z : C) (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    rightWhisker Z (of A s x) = of A ((α_ (I.obj A) X Z).inv ≫ (s ▷ Z)) x :=
  lift_of (rightFamily Z) (rightFamily_balance Z) A s x

variable (J : S ⥤ Center C)

/-- Forget the half-braiding at the coefficient spaces. -/
abbrev centralImage := J ⋙ Center.forget C

/-- The chosen passage of a sector leg past an ambient object. -/
def centralPassage (A : S) (Z : C) : (centralImage J).obj A ⊗ Z ≅ Z ⊗ (centralImage J).obj A :=
  (J.obj A).2.β Z

/-- Reassociate and pass the sector leg before applying a left-whiskered coefficient. -/
def leftRoute (A : S) (Z X : C) : (centralImage J).obj A ⊗ (Z ⊗ X) ⟶ Z ⊗ ((centralImage J).obj A ⊗ X) :=
  (α_ ((centralImage J).obj A) Z X).inv ≫ (centralPassage J A Z).hom ▷ X ≫
    (α_ Z ((centralImage J).obj A) X).hom

/-- Left whiskering of a coefficient by `Z`, routed past the central sector. -/
def leftCoefficient (Z : C) {A : S} (s : (centralImage J).obj A ⊗ X ⟶ Y) :
    (centralImage J).obj A ⊗ (Z ⊗ X) ⟶ Z ⊗ Y :=
  leftRoute J A Z X ≫ Z ◁ s

noncomputable def leftFamily (Z : C) (A : S) :
    ((centralImage J).obj A ⊗ X ⟶ Y) →ₗ[ℂ] (F.obj A) →ₗ[ℂ] Hom (centralImage J) F (Z ⊗ X) (Z ⊗ Y) :=
  LinearMap.mk₂ ℂ (fun s x => of (I := centralImage J) A (leftCoefficient J Z s) x)
    (by
      intro s t x
      rw [← of_add_left (I := centralImage J) A]
      congr 1
      simp only [leftCoefficient, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add])
    (by
      intro c s x
      rw [← of_smul_left (I := centralImage J) A]
      congr 1
      simp only [leftCoefficient, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul])
    (fun s => of_add_right (I := centralImage J) (F := F) A (leftCoefficient J Z s))
    (fun c s => of_smul_right (I := centralImage J) (F := F) A c (leftCoefficient J Z s))

theorem leftFamily_balance (Z : C) {A B : S} (a : A ⟶ B)
    (s : (centralImage J).obj B ⊗ X ⟶ Y) (x : F.obj A) :
    leftFamily J Z A (((centralImage J).map a ▷ X) ≫ s) x = leftFamily J Z B s (F.map a x) := by
  have central : ((centralImage J).map a ▷ Z) ≫ (centralPassage J B Z).hom =
      (centralPassage J A Z).hom ≫ Z ◁ (centralImage J).map a := (J.map a).comm Z
  simp only [leftFamily, LinearMap.mk₂_apply, leftCoefficient, leftRoute, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← central,
    comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc]
  exact of_balance (I := centralImage J) a _ x

/-- Left whiskering through the specified central image. -/
noncomputable def leftWhisker (Z : C) :
    Hom (centralImage J) F X Y →ₗ[ℂ] Hom (centralImage J) F (Z ⊗ X) (Z ⊗ Y) :=
  lift (leftFamily J Z) (leftFamily_balance J Z)

/-- Left whiskering a pure arrow routes the sector leg through the central passage. -/
@[simp]
theorem leftWhisker_of (Z : C) (A : S) (s : (centralImage J).obj A ⊗ X ⟶ Y) (x : F.obj A) :
    leftWhisker J Z (of (I := centralImage J) A s x) = of (I := centralImage J) A (leftCoefficient J Z s) x :=
  lift_of (I := centralImage J) (leftFamily J Z) (leftFamily_balance J Z) A s x

variable [MonoidalCategory S] [J.OplaxMonoidal] [F.LaxMonoidal] {W Z : C}

/-- The bilinear tensor operation, with the sector leg of the second
arrow moved through the first output by the half-braiding. -/
noncomputable def tensorArrow : Hom (centralImage J) F X Y →ₗ[ℂ] Hom (centralImage J) F W Z →ₗ[ℂ]
    Hom (centralImage J) F (X ⊗ W) (Y ⊗ Z) :=
  LinearMap.mk₂ ℂ (fun f g => comp (rightWhisker W f) (leftWhisker J Y g))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- The tensor product of two pure coend arrows is the pure composite of the right coefficient of
    the first and the left coefficient of the second. -/
theorem tensorArrow_of {A B : S}
    (s : (centralImage J).obj A ⊗ X ⟶ Y) (x : F.obj A)
    (t : (centralImage J).obj B ⊗ W ⟶ Z) (y : F.obj B) :
    tensorArrow J (of (I := centralImage J) A s x) (of (I := centralImage J) B t y) =
      compPure (I := centralImage J) (rightCoefficient W s) x (leftCoefficient J Y t) y := by
  simp only [tensorArrow, LinearMap.mk₂_apply, leftWhisker_of]
  rw [rightWhisker_of (I := centralImage J), comp_of]
  rfl

end SymPlGH.CompactOpening
