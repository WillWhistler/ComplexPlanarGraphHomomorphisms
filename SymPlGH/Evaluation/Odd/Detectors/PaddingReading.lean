module

public import SymPlGH.Evaluation.Odd.Detectors.PaddingData

/-!
# The padding from a coordinate reading and two cancelling pads (Lemma 15.16)

Lemma 15.16 and its proof, the padding: with `M := pW`, `H := Wᵛp` and
`Z_T := M T H`, the two pads are faithful (Lemma 15.17) and cancel; cancellation on the left by `M` has an
explicit inverse on maps of the form `1_M f`.

A *coordinate reading* of the opened category is a faithful `ℂ`-linear reading of objects by
coordinate spaces and of maps by matrices, compositional and preserving adjoints (for the words read
as bimodules over the reference: the coordinates of the bimodules). With two pads `M`, `H` whose
whiskerings cancel (`f ↦ 1_M ⊗ f` and `f ↦ f ⊗ 1_H` injective, Lemma 15.16), the padded object
`M A H` read in coordinates and the padded maps `1_M f 1_H` give the first half of `PaddingData`;
with the free presentations of the probe (Lemma 15.16) they give all of it
(`PaddingPresentations.toPaddingData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

variable (d) in
/-- **A coordinate reading** of a `ℂ`-linear dagger category: objects read by coordinate spaces,
maps by matrices, faithfully, compositionally and preserving adjoints. -/
structure PadCoordReading where
  obj : C → Coord
  map : ∀ {A B : C}, (A ⟶ B) →ₗ[ℂ] (obj A ⟶ obj B)
  map_id : ∀ A : C, map (𝟙 A) = 𝟙 (obj A)
  map_comp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), map (f ≫ g) = map f ≫ map g
  map_adjoint : ∀ {A B : C} (f : A ⟶ B), map (d.adjoint f) = Coord.dagger.adjoint (map f)
  map_injective : ∀ {A B : C}, Function.Injective (map (A := A) (B := B))

/-- **The padding data** from a coordinate reading, two cancelling pads and the free presentations
of the probe `X` through the padded objects (Lemma 15.16). -/
structure PaddingPresentations (κ : PadCoordReading d) (M H X : C) where
  left_cancel : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g
  right_cancel : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g
  Xo : Coord
  presL : ∀ A : C, κ.obj ((M ⊗ (X ⊗ A)) ⊗ H) ≅ Xo ⊗ κ.obj ((M ⊗ A) ⊗ H)
  presR : ∀ A : C, κ.obj ((M ⊗ (A ⊗ X)) ⊗ H) ≅ κ.obj ((M ⊗ A) ⊗ H) ⊗ Xo
  presL_unitary : ∀ A, Coord.dagger.adjoint (presL A).hom = (presL A).inv
  presR_unitary : ∀ A, Coord.dagger.adjoint (presR A).hom = (presR A).inv
  presL_natural : ∀ {A B : C} (f : A ⟶ B),
    κ.map ((M ◁ (X ◁ f)) ▷ H) = (presL A).hom ≫ (Xo ◁ κ.map ((M ◁ f) ▷ H)) ≫ (presL B).inv
  presR_natural : ∀ {A B : C} (f : A ⟶ B),
    κ.map ((M ◁ (f ▷ X)) ▷ H) = (presR A).hom ≫ (κ.map ((M ◁ f) ▷ H) ▷ Xo) ≫ (presR B).inv

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H X : C}

/-- **The padding data** (Lemma 15.16). -/
def toPaddingData (P : PaddingPresentations κ M H X) : PaddingData d X where
  padObj A := κ.obj ((M ⊗ A) ⊗ H)
  padMap :=
    { toFun := fun f => κ.map ((M ◁ f) ▷ H)
      map_add' := fun f g => by
        rw [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight, map_add]
      map_smul' := fun c f => by
        rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, map_smul]; rfl }
  padMap_id A := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight, κ.map_id]
  padMap_comp f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, κ.map_comp]
  padMap_adjoint f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← κ.map_adjoint, d.adjoint_whiskerRight,
      d.adjoint_whiskerLeft]
  padMap_injective := by
    intro A B f g h
    exact P.left_cancel (P.right_cancel (κ.map_injective h))
  Xo := P.Xo
  presL := P.presL
  presR := P.presR
  presL_unitary := P.presL_unitary
  presR_unitary := P.presR_unitary
  presL_natural f := P.presL_natural f
  presR_natural f := P.presR_natural f

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
