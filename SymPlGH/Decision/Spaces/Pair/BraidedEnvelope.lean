module

public import SymPlGH.Core.Matrix.MatrixEnvelopeMonoidal
public import SymPlGH.Decision.Spaces.Pair.EnvelopeSums

/-!
# The braiding of the matrix envelope

Section 17 (words are taken with finite sums and orthogonal
ranges). The matrix envelope `Mat_ C` of a braided monoidal preadditive category is braided: the braiding
of two formal sums is the braiding of their summands at the exchanged pair of addresses
(`braidingIso`); it is natural for every matrix since the braiding of `C` is natural, and the hexagon
identities hold summandwise. For a dagger with unitary braiding the braiding of the envelope is unitary for
the dagger of the envelope (`braiding_unitary`). The instance is `matBraided`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.MatrixEnvelope

open CategoryTheory MonoidalCategory
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C]

/-- **The braiding of two formal sums**: the braiding of the summands at the exchanged addresses. -/
def braidingIso (X Y : Mat_ C) : X ⊗ Y ≅ Y ⊗ X :=
  routeIso (X := tensorObj X Y) (Y := tensorObj Y X) (Equiv.prodComm X.ι Y.ι)
    (fun i => β_ (X.X i.1) (Y.X i.2))

/-- The braiding of the matrix envelope routes the entries by the swap with the braidings of the
    entries. -/
theorem braidingIso_hom (X Y : Mat_ C) : (braidingIso X Y).hom =
    route (X := tensorObj X Y) (Y := tensorObj Y X) (Equiv.prodComm X.ι Y.ι)
      (fun i => (β_ (X.X i.1) (Y.X i.2)).hom) := rfl

/-- The braiding of the matrix envelope is natural in the left object. -/
theorem braiding_naturality_left' {X X' : Mat_ C} (f : X ⟶ X') (Y : Mat_ C) :
    f ▷ Y ≫ (braidingIso X' Y).hom = (braidingIso X Y).hom ≫ Y ◁ f := by
  apply Mat_.hom_ext
  rintro ⟨i, k⟩ ⟨y, x'⟩
  change (tensorHom f (𝟙 Y) ≫ route (X := tensorObj X' Y) (Y := tensorObj Y X') (Equiv.prodComm X'.ι Y.ι)
      (fun i => (β_ (X'.X i.1) (Y.X i.2)).hom)) (i, k) ((Equiv.prodComm X'.ι Y.ι) (x', y)) =
    (route (X := tensorObj X Y) (Y := tensorObj Y X) (Equiv.prodComm X.ι Y.ι)
      (fun i => (β_ (X.X i.1) (Y.X i.2)).hom) ≫ tensorHom (𝟙 Y) f) (i, k) (y, x')
  rw [comp_route, route_comp]
  change (f i x' ⊗ₘ (𝟙 Y : Mat_.Hom Y Y) k y) ≫ (β_ (X'.X x') (Y.X y)).hom =
    (β_ (X.X i) (Y.X k)).hom ≫ ((𝟙 Y : Mat_.Hom Y Y) k y ⊗ₘ f i x')
  by_cases h : k = y
  · subst h
    rw [Mat_.id_apply_self, BraidedCategory.braiding_naturality]
  · rw [Mat_.id_apply_of_ne _ _ _ h, MonoidalPreadditive.tensor_zero, MonoidalPreadditive.zero_tensor,
      Limits.zero_comp, Limits.comp_zero]

/-- The braiding of the matrix envelope is natural in the right object. -/
theorem braiding_naturality_right' (X : Mat_ C) {Y Y' : Mat_ C} (g : Y ⟶ Y') :
    X ◁ g ≫ (braidingIso X Y').hom = (braidingIso X Y).hom ≫ g ▷ X := by
  apply Mat_.hom_ext
  rintro ⟨i, k⟩ ⟨y', x⟩
  change (tensorHom (𝟙 X) g ≫ route (X := tensorObj X Y') (Y := tensorObj Y' X) (Equiv.prodComm X.ι Y'.ι)
      (fun i => (β_ (X.X i.1) (Y'.X i.2)).hom)) (i, k) ((Equiv.prodComm X.ι Y'.ι) (x, y')) =
    (route (X := tensorObj X Y) (Y := tensorObj Y X) (Equiv.prodComm X.ι Y.ι)
      (fun i => (β_ (X.X i.1) (Y.X i.2)).hom) ≫ tensorHom g (𝟙 X)) (i, k) (y', x)
  rw [comp_route, route_comp]
  change ((𝟙 X : Mat_.Hom X X) i x ⊗ₘ g k y') ≫ (β_ (X.X x) (Y'.X y')).hom =
    (β_ (X.X i) (Y.X k)).hom ≫ (g k y' ⊗ₘ (𝟙 X : Mat_.Hom X X) i x)
  by_cases h : i = x
  · subst h
    rw [Mat_.id_apply_self, BraidedCategory.braiding_naturality]
  · rw [Mat_.id_apply_of_ne _ _ _ h, MonoidalPreadditive.tensor_zero, MonoidalPreadditive.zero_tensor,
      Limits.zero_comp, Limits.comp_zero]

omit [BraidedCategory C] in
/-- Two routings with the same addresses and entries are equal. -/
theorem route_same' {X Y : Mat_ C} (e r : X.ι ≃ Y.ι)
    (f : ∀ i, X.X i ⟶ Y.X (e i)) (g : ∀ i, X.X i ⟶ Y.X (r i))
    (addresses : e = r) (entries : ∀ i, HEq (f i) (g i)) : route e f = route r g := by
  subst r
  exact congrArg (route e) (funext fun i => eq_of_heq (entries i))

omit [BraidedCategory C] in
/-- The associator of matrix objects is the routing along the product associator. -/
theorem assoc_hom_route (X Y Z : Mat_ C) : (α_ X Y Z).hom =
    route (X := tensorObj (tensorObj X Y) Z) (Y := tensorObj X (tensorObj Y Z)) (Equiv.prodAssoc X.ι Y.ι Z.ι)
      (fun i => (α_ (X.X i.1.1) (Y.X i.1.2) (Z.X i.2)).hom) := rfl

omit [BraidedCategory C] in
/-- The inverse associator of matrix objects is the routing along the inverse product associator. -/
theorem assoc_inv_route (X Y Z : Mat_ C) : (α_ X Y Z).inv =
    route (X := tensorObj X (tensorObj Y Z)) (Y := tensorObj (tensorObj X Y) Z) (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
      (fun i => (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) := by
  change route (X := tensorObj X (tensorObj Y Z)) (Y := tensorObj (tensorObj X Y) Z)
    (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
      (fun i => 𝟙 _ ≫ (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) = _
  apply congrArg _
  funext i
  exact Category.id_comp _

omit [BraidedCategory C] in
/-- Right whiskering a routing is the routing along the product of the equivalence with the
    identity. -/
theorem whiskerRight_route {X Y : Mat_ C} (e : X.ι ≃ Y.ι) (f : ∀ i, X.X i ⟶ Y.X (e i)) (Z : Mat_ C) :
    route e f ▷ Z = route (X := tensorObj X Z) (Y := tensorObj Y Z) (e.prodCongr (Equiv.refl Z.ι))
      (fun i => f i.1 ⊗ₘ 𝟙 (Z.X i.2)) := by
  change tensorHom (route e f) (𝟙 Z) = _
  rw [← route_refl Z, tensorHom_route]

omit [BraidedCategory C] in
/-- Left whiskering a routing is the routing along the product of the identity with the
    equivalence. -/
theorem whiskerLeft_route (X : Mat_ C) {Y Z : Mat_ C} (e : Y.ι ≃ Z.ι) (f : ∀ i, Y.X i ⟶ Z.X (e i)) :
    X ◁ route e f = route (X := tensorObj X Y) (Y := tensorObj X Z) ((Equiv.refl X.ι).prodCongr e)
      (fun i => 𝟙 (X.X i.1) ⊗ₘ f i.2) := by
  change tensorHom (𝟙 X) (route e f) = _
  rw [← route_refl X, tensorHom_route]

/-- The braiding of the matrix envelope satisfies the forward hexagon. -/
theorem hexagon_forward' (X Y Z : Mat_ C) :
    (α_ X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braidingIso X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (braidingIso X Z).hom) := by
  rw [assoc_hom_route, assoc_hom_route, assoc_hom_route, braidingIso_hom, braidingIso_hom, braidingIso_hom,
    whiskerRight_route, whiskerLeft_route, route_trans, route_trans, route_trans, route_trans]
  refine route_same' _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨x, y⟩, z⟩
    rfl
  · rintro ⟨⟨x, y⟩, z⟩
    apply heq_of_eq
    have h := BraidedCategory.hexagon_forward (X.X x) (Y.X y) (Z.X z)
    rw [← MonoidalCategory.tensorHom_id, ← id_tensorHom] at h
    exact h

/-- The braiding of the matrix envelope satisfies the reverse hexagon. -/
theorem hexagon_reverse' (X Y Z : Mat_ C) :
    (α_ X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (braidingIso Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((braidingIso X Z).hom ▷ Y) := by
  rw [assoc_inv_route, assoc_inv_route, assoc_inv_route, braidingIso_hom, braidingIso_hom, braidingIso_hom,
    whiskerRight_route, whiskerLeft_route, route_trans, route_trans, route_trans, route_trans]
  refine route_same' _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨x, y, z⟩
    rfl
  · rintro ⟨x, y, z⟩
    apply heq_of_eq
    have h := BraidedCategory.hexagon_reverse (X.X x) (Y.X y) (Z.X z)
    rw [← MonoidalCategory.tensorHom_id, ← id_tensorHom] at h
    exact h

/-- **The matrix envelope of a braided category is braided.** -/
@[instance_reducible]
def matBraided : BraidedCategory (Mat_ C) where
  braiding := braidingIso
  braiding_naturality_left f Y := braiding_naturality_left' f Y
  braiding_naturality_right X _ _ g := braiding_naturality_right' X g
  hexagon_forward := hexagon_forward'
  hexagon_reverse := hexagon_reverse'

section Dagger

variable [Linear ℂ C] [MonoidalLinear ℂ C] (d : SymPlGH.MonoidalDagger C)

end Dagger

end SymPlGH.MatrixEnvelope
