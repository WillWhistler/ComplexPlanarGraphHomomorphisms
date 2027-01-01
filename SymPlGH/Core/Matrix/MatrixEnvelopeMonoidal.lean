module

public import SymPlGH.Core.Matrix.MatrixEnvelopeRoutes
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tensor products of finite matrix sums

A tensor keeps its two summand addresses. Rebracketings use the
corresponding index bijections with the original structural maps
at the selected entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MatrixEnvelope

open CategoryTheory MonoidalCategory Limits
open scoped Classical

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

set_option backward.isDefEq.respectTransparency.types false

/-- The single empty factor as a one-summand tensor unit. -/
abbrev unit : Mat_ C := ⟨Unit, fun _ => 𝟙_ C⟩

def MatrixEnvelopeMonoidal.associator (X Y Z : Mat_ C) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  routeIso (Equiv.prodAssoc X.ι Y.ι Z.ι) fun i => α_ (X.X i.1.1) (Y.X i.1.2) (Z.X i.2)
open MatrixEnvelopeMonoidal

def MatrixEnvelopeMonoidal.leftUnitor (X : Mat_ C) : tensorObj unit X ≅ X :=
  routeIso (Equiv.uniqueProd X.ι Unit) fun i => λ_ (X.X i.2)

def MatrixEnvelopeMonoidal.rightUnitor (X : Mat_ C) : tensorObj X unit ≅ X :=
  routeIso (Equiv.prodUnique X.ι Unit) fun i => ρ_ (X.X i.1)

theorem MatrixEnvelopeMonoidal.tensorHom_id (X Y : Mat_ C) :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  rw [← route_refl X, ← route_refl Y, tensorHom_route]
  change route (X := tensorObj X Y) (Y := tensorObj X Y) (Equiv.refl (X.ι × Y.ι)) (fun i => 𝟙 (X.X i.1) ⊗ₘ 𝟙 (Y.X i.2)) = _
  have reads : (fun i : X.ι × Y.ι => 𝟙 (X.X i.1) ⊗ₘ 𝟙 (Y.X i.2)) =
      (fun i => 𝟙 ((tensorObj X Y).X i)) := funext fun i => id_tensorHom_id _ _
  exact (congrArg (route (X := tensorObj X Y) (Y := tensorObj X Y) (Equiv.refl _)) reads).trans
    (route_refl (tensorObj X Y))

omit [MonoidalPreadditive C] in
theorem MatrixEnvelopeMonoidal.associator_natural {X X' Y Y' Z Z' : Mat_ C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorHom (tensorHom f g) h ≫ (associator X' Y' Z').hom =
      (associator X Y Z).hom ≫ tensorHom f (tensorHom g h) := by
  apply Mat_.hom_ext
  rintro ⟨⟨i,j⟩,k⟩ ⟨i',j',k'⟩
  let e := Equiv.prodAssoc X'.ι Y'.ι Z'.ι
  change (tensorHom (tensorHom f g) h ≫ route (Y := tensorObj X' (tensorObj Y' Z')) e _ :
    tensorObj (tensorObj X Y) Z ⟶ _) ((i,j),k) (e ((i',j'),k')) = _
  unfold associator routeIso
  erw [comp_route, route_comp]
  exact MonoidalCategory.associator_naturality (f i i') (g j j') (h k k')

omit [MonoidalPreadditive C] in
theorem MatrixEnvelopeMonoidal.leftUnitor_natural {X Y : Mat_ C} (f : X ⟶ Y) :
    tensorHom (𝟙 unit) f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f := by
  apply Mat_.hom_ext
  rintro ⟨u,i⟩ j
  cases u
  let e := Equiv.uniqueProd Y.ι Unit
  change (tensorHom (𝟙 unit) f ≫ route e _ : tensorObj unit X ⟶ Y) ((),i) (e ((),j)) = _
  unfold leftUnitor routeIso
  erw [comp_route, route_comp]
  change (((𝟙 (unit : Mat_ C)) : Mat_.Hom unit unit) () () ⊗ₘ f i j) ≫ (λ_ (Y.X j)).hom =
    (λ_ (X.X i)).hom ≫ f i j
  rw [Mat_.id_apply_self, id_tensorHom]
  exact MonoidalCategory.leftUnitor_naturality (f i j)

omit [MonoidalPreadditive C] in
theorem MatrixEnvelopeMonoidal.rightUnitor_natural {X Y : Mat_ C} (f : X ⟶ Y) :
    tensorHom f (𝟙 unit) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f := by
  apply Mat_.hom_ext
  rintro ⟨i,u⟩ j
  cases u
  let e := Equiv.prodUnique Y.ι Unit
  change (tensorHom f (𝟙 unit) ≫ route e _ : tensorObj X unit ⟶ Y) (i,()) (e (j,())) = _
  unfold rightUnitor routeIso
  erw [comp_route, route_comp]
  change (f i j ⊗ₘ ((𝟙 (unit : Mat_ C)) : Mat_.Hom unit unit) () ()) ≫ (ρ_ (Y.X j)).hom =
    (ρ_ (X.X i)).hom ≫ f i j
  rw [Mat_.id_apply_self, MonoidalCategory.tensorHom_id]
  exact MonoidalCategory.rightUnitor_naturality (f i j)

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private theorem route_same {X Y : Mat_ C} (e r : X.ι ≃ Y.ι)
    (f : ∀ i, X.X i ⟶ Y.X (e i)) (g : ∀ i, X.X i ⟶ Y.X (r i))
    (addresses : e = r) (entries : ∀ i, HEq (f i) (g i)) : route e f = route r g := by
  subst r
  exact congrArg (route e) (funext fun i => eq_of_heq (entries i))

theorem MatrixEnvelopeMonoidal.pentagon (W X Y Z : Mat_ C) :
    tensorHom (associator W X Y).hom (𝟙 Z) ≫
      (associator W (tensorObj X Y) Z).hom ≫ tensorHom (𝟙 W) (associator X Y Z).hom =
    (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom := by
  unfold associator routeIso
  rw [← route_refl W, ← route_refl Z, tensorHom_route, tensorHom_route,
    route_trans, route_trans, route_trans]
  refine route_same _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟨w,x⟩,y⟩,z⟩
    rfl
  · rintro ⟨⟨⟨w,x⟩,y⟩,z⟩
    apply heq_of_eq
    have same := MonoidalCategory.pentagon (W.X w) (X.X x) (Y.X y) (Z.X z)
    rw [← MonoidalCategory.tensorHom_id, ← id_tensorHom] at same
    exact same

theorem MatrixEnvelopeMonoidal.triangle (X Y : Mat_ C) :
    (associator X unit Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom =
      tensorHom (rightUnitor X).hom (𝟙 Y) := by
  unfold associator leftUnitor rightUnitor routeIso
  rw [← route_refl X, ← route_refl Y, tensorHom_route, tensorHom_route, route_trans]
  refine route_same _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨x,u⟩,y⟩
    rfl
  · rintro ⟨⟨x,u⟩,y⟩
    apply heq_of_eq
    have same := MonoidalCategory.triangle (X.X x) (Y.X y)
    rw [← id_tensorHom, ← MonoidalCategory.tensorHom_id] at same
    exact same

instance : MonoidalCategoryStruct (Mat_ C) where
  tensorObj := tensorObj
  tensorUnit := unit
  whiskerLeft X := tensorHom (𝟙 X)
  whiskerRight f X := tensorHom f (𝟙 X)
  tensorHom := tensorHom
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

instance : MonoidalCategory (Mat_ C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ => (tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := associator_natural)
    (leftUnitor_naturality := leftUnitor_natural)
    (rightUnitor_naturality := rightUnitor_natural)
    (pentagon := pentagon)
    (triangle := triangle)

instance : MonoidalPreadditive (Mat_ C) where
  whiskerLeft_zero := by
    intro X Y Z
    apply Mat_.hom_ext
    intro i j
    apply MonoidalPreadditive.tensor_zero
  zero_whiskerRight := by
    intro X Y Z
    apply Mat_.hom_ext
    intro i j
    apply MonoidalPreadditive.zero_tensor
  whiskerLeft_add := by
    intro X Y Z f g
    apply Mat_.hom_ext
    intro i j
    apply MonoidalPreadditive.tensor_add
  add_whiskerRight := by
    intro X Y Z f g
    apply Mat_.hom_ext
    intro i j
    apply MonoidalPreadditive.add_tensor

end SymPlGH.MatrixEnvelope
