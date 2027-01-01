module

public import SymPlGH.Core.IdempotentCompletionHalfBraiding

/-!
# Strong monoidal inclusion of central objects into the completion

The original unit and tensor comparisons keep the same ambient
carriers. At each split host they intertwine the passages by
compressing the original ordered identity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IdempotentCompletion

open CategoryTheory Idempotents MonoidalCategory
open Functor.LaxMonoidal (ε μ)

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The monoidal structure on the Karoubi envelope. -/
local instance centralCornerMonoidal : MonoidalCategory (Karoubi C) := monoidal

local notation "J" => toKaroubi C

set_option backward.isDefEq.respectTransparency.types false

theorem includeCentralUnit_pass (U : Karoubi C) :
    PassageEquation (𝟙_ (Center (Karoubi C))) (includeCentral (𝟙_ (Center C)))
      (𝟙 (𝟙_ (Karoubi C))) U := by
  unfold PassageEquation
  erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Center.tensorUnit_β,
    Iso.trans_hom, Iso.symm_hom]
  change (includePassageIso (𝟙_ (Center C)).2 U).hom = (leftUnitor U).hom ≫ (rightUnitor U).inv
  simp only [includePassageIso, leftUnitor, rightUnitor, Center.tensorUnit_β, Iso.trans_hom,
    Iso.symm_hom, forward_corner, inverse_corner, cornerHom_comp]
  apply Karoubi.hom_ext
  rfl

theorem includeCentralTensor_pass (B D : Center C) (U : Karoubi C) :
    PassageEquation (includeCentral B ⊗ includeCentral D) (includeCentral (B ⊗ D))
      (includeTensorIso B.1 D.1).hom U := by
  unfold PassageEquation
  simp only [Center.tensor_β, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  let BX := (J).obj B.1
  let DX := (J).obj D.1
  let P := (includePassageIso B.2 U).hom
  let Q := (includePassageIso D.2 U).hom
  let R := (includePassageIso (Center.tensorObj B D).2 U).hom
  let h := (includeTensorIso B.1 D.1).hom
  change tensorHom h (𝟙 U) ≫ R =
    ((associator BX DX U).hom ≫ tensorHom (𝟙 BX) Q ≫ (associator BX U DX).inv ≫
      tensorHom P (𝟙 DX) ≫ (associator U BX DX).hom) ≫ tensorHom (𝟙 U) h
  unfold R h P Q
  simp only [includePassageIso, includeTensorIso, associator, forward_corner, inverse_corner,
    corner_whiskerRight, corner_whiskerLeft, cornerHom_comp]
  apply Karoubi.hom_ext
  erw [cornerHom_comp, cornerHom_f]
  erw [Center.tensor_β]
  simp only [Iso.refl_hom, Category.assoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  erw [cornerHom_f, id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]
  rfl

/-- The inclusion through the same natural host passages. -/
def centralInclusion : Center C ⥤ Center (Karoubi C) where
  obj := includeCentral
  map f := ⟨(J).map f.f, fun U => includeCentral_passage f U⟩
  map_id X := Center.ext _ _ ((J).map_id X.1)
  map_comp f g := Center.ext _ _ ((J).map_comp f.f g.f)

def centralTensorIso (X Y : Center C) :
    includeCentral X ⊗ includeCentral Y ≅ includeCentral (X ⊗ Y) :=
  let f : includeCentral X ⊗ includeCentral Y ⟶ includeCentral (X ⊗ Y) :=
    ⟨(includeTensorIso X.1 Y.1).hom, includeCentralTensor_pass X Y⟩
  letI : IsIso f.f := inferInstanceAs (IsIso (includeTensorIso X.1 Y.1).hom)
  Center.isoMk f

/-- The inclusion preserves the unit and ordered tensors in the centre. -/
def centralInclusionCoreMonoidal : (centralInclusion (C := C)).CoreMonoidal where
  εIso :=
    let f : 𝟙_ (Center (Karoubi C)) ⟶ includeCentral (𝟙_ (Center C)) :=
      ⟨𝟙 _, includeCentralUnit_pass⟩
    @Center.isoMk _ _ _ _ _ f (by
      change IsIso (𝟙 (𝟙_ (Karoubi C)))
      infer_instance)
  μIso := centralTensorIso
  μIso_hom_natural_left f X := by
    apply Center.ext
    exact (includeCoreMonoidal (C := C)).μIso_hom_natural_left f.f X.1
  μIso_hom_natural_right X f := by
    apply Center.ext
    exact (includeCoreMonoidal (C := C)).μIso_hom_natural_right X.1 f.f
  associativity X Y Z := by
    apply Center.ext
    exact (includeCoreMonoidal (C := C)).associativity X.1 Y.1 Z.1
  left_unitality X := by
    apply Center.ext
    exact (includeCoreMonoidal (C := C)).left_unitality X.1
  right_unitality X := by
    apply Center.ext
    exact (includeCoreMonoidal (C := C)).right_unitality X.1

instance : (centralInclusion (C := C)).Monoidal := centralInclusionCoreMonoidal.toMonoidal

/-- The central inclusion sends a central morphism `f` to the morphism with underlying map `J.map
    f.f`. -/
@[simp]
theorem centralInclusion_map_f {B D : Center C} (f : B ⟶ D) :
    ((centralInclusion (C := C)).map f).f = (J).map f.f := rfl

/-- The unit of the central inclusion is the identity. -/
@[simp]
theorem centralInclusion_ε_f :
    (ε (centralInclusion (C := C))).f = 𝟙 (𝟙_ (Karoubi C)) := rfl

/-- The tensorator of the central inclusion at `B` and `D` has underlying morphism the inclusion
    tensor isomorphism of `B` and `D`. -/
@[simp]
theorem centralInclusion_μ_f (B D : Center C) :
    (μ (centralInclusion (C := C)) B D).f = (includeTensorIso B.1 D.1).hom := rfl

local notation "E" => centralInclusion (C := C)

end SymPlGH.IdempotentCompletion
