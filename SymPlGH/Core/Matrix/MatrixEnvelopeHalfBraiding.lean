module

public import SymPlGH.Core.Matrix.MatrixEnvelopeMonoidal
public import SymPlGH.Core.CentralPassageWords

/-!
# Half-braidings at finite sums of host objects

The original passage acts separately at each original summand,
with the exact bijection of its two summand addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MatrixEnvelope

open CategoryTheory MonoidalCategory
open scoped Classical

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

local notation "E" => Mat_.embedding C

set_option backward.isDefEq.respectTransparency.types false

/-- A single occupied factor passes every summand at its original address. -/
def embeddingPassageIso {X : C} (b : HalfBraiding X) (U : Mat_ C) :
    (E).obj X ⊗ U ≅ U ⊗ (E).obj X :=
  routeIso (Equiv.prodComm Unit U.ι) (fun i => b.β (U.X i.2))

omit [MonoidalPreadditive C] in
private theorem associator_inv_route (X Y Z : Mat_ C) :
    (α_ X Y Z).inv = route (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
      (Equiv.prodAssoc X.ι Y.ι Z.ι).symm (fun i => (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) := by
  change route (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
    (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
      (fun i => 𝟙 _ ≫ (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) = _
  apply congrArg _
  funext i
  exact Category.id_comp _

omit [MonoidalPreadditive C] in
private theorem passage_natural {X : C} (b : HalfBraiding X) {U V : Mat_ C} (f : U ⟶ V) :
    ((E).obj X ◁ f) ≫ (embeddingPassageIso b V).hom =
      (embeddingPassageIso b U).hom ≫ f ▷ (E).obj X := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,i⟩ ⟨j,⟨⟩⟩
  change (tensorHom (𝟙 ((E).obj X)) f ≫ route (X := (E).obj X ⊗ V) (Y := V ⊗ (E).obj X)
      (Equiv.prodComm Unit V.ι) fun k => (b.β (V.X k.2)).hom)
      ((),i) ((Equiv.prodComm Unit V.ι) ((),j)) =
    (route (X := (E).obj X ⊗ U) (Y := U ⊗ (E).obj X)
      (Equiv.prodComm Unit U.ι) (fun k => (b.β (U.X k.2)).hom) ≫
      tensorHom f (𝟙 ((E).obj X))) ((),i) (j,())
  erw [comp_route, route_comp]
  change ((((𝟙 ((E).obj X)) : Mat_.Hom _ _) () ()) ⊗ₘ f i j) ≫ (b.β (V.X j)).hom =
    (b.β (U.X i)).hom ≫ (f i j ⊗ₘ (((𝟙 ((E).obj X)) : Mat_.Hom _ _) () ()))
  erw [Mat_.id_apply_self, id_tensorHom, MonoidalCategory.tensorHom_id]
  exact b.naturality (f i j)

end SymPlGH.MatrixEnvelope
