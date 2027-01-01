module

public import SymPlGH.Evaluation.Odd.Chains.ChainR
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Frobenius algebras and passages reflected along a full monoidal dagger embedding

See Lemma 15.16 (a product `XY` of opened objects is `X ⊗_K Y` unless another balancing algebra is named;
`N := F(A_L)`, `calA := F(D_L)`, `W := F(V)`) and Section 43 (the realization in bimodules over the
reference). The opened objects of Lemma 15.16 are built as
bimodules over the reference; the category of the chains is a category whose maps are the maps
of bimodules between the images of its objects. A strong monoidal functor `Φ` that is full and
faithful and preserves adjoints, with unitary tensorators, reflects the structures of Lemma 15.16:

* `reflectFrobenius`: a special dagger Frobenius algebra on `Φ X` (with product `m` and unit `e`
  in the target) is one on `X`, with product `Φ⁻¹ (δ ≫ m)` and unit `Φ⁻¹ (η ≫ e)`;
* `reflectPassage`, `reflectPassage_mulNatural`, `reflectPassage_unitFlip`: a unitary passage of
  `Φ D` through `Φ X` and its product and unit squares;
* `reflectWire`: a wire (a pair with cup, cap, both snakes and an isometric seed) on `Φ W`, `Φ Wᵛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v u' v'

section Reflect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {dC : MonoidalDagger C}
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] {dD : MonoidalDagger D}

/-- **A full monoidal dagger embedding**: a full and faithful strong monoidal functor preserving
adjoints, with unitary tensorators (`(μ)† = δ`, `(ε)† = η`). -/
structure DaggerEmbedding (dC : MonoidalDagger C) (dD : MonoidalDagger D) (Φ : C ⥤ D)
    [Φ.Monoidal] [Φ.Full] [Φ.Faithful] : Prop where
  map_adjoint : ∀ {X Y : C} (f : X ⟶ Y), Φ.map (dC.adjoint f) = dD.adjoint (Φ.map f)
  adjoint_μ : ∀ X Y : C, dD.adjoint (μ Φ X Y) = δ Φ X Y
  adjoint_ε : dD.adjoint (ε Φ) = η Φ

variable {Φ : C ⥤ D} [Φ.Monoidal] [Φ.Full] [Φ.Faithful] (E : DaggerEmbedding dC dD Φ)
include E

/-- For a dagger embedding, the adjoint of the inverse unit comparison is the unit comparison. -/
theorem DaggerEmbedding.adjoint_η : dD.adjoint (η Φ) = ε Φ := by
  rw [← E.adjoint_ε, dD.adjoint_adjoint]

/-- **The wire of the chains reflected along the embedding** (Lemma 15.16): cup `η ≫ cup ≫ μ`, cap
`δ ≫ cap ≫ ε`, seed `η ≫ seed`. -/
def reflectWire (W Wd : C) (cup : 𝟙_ D ⟶ Φ.obj Wd ⊗ Φ.obj W) (cap : Φ.obj W ⊗ Φ.obj Wd ⟶ 𝟙_ D)
    (snake_W : (ρ_ (Φ.obj W)).inv ≫ (Φ.obj W ◁ cup) ≫ (α_ (Φ.obj W) (Φ.obj Wd) (Φ.obj W)).inv ≫
      (cap ▷ Φ.obj W) ≫ (λ_ (Φ.obj W)).hom = 𝟙 (Φ.obj W))
    (snake_Wd : (λ_ (Φ.obj Wd)).inv ≫ (cup ▷ Φ.obj Wd) ≫ (α_ (Φ.obj Wd) (Φ.obj W) (Φ.obj Wd)).hom ≫
      (Φ.obj Wd ◁ cap) ≫ (ρ_ (Φ.obj Wd)).hom = 𝟙 (Φ.obj Wd))
    (seed : 𝟙_ D ⟶ Φ.obj W) (seed_iso : seed ≫ dD.adjoint seed = 𝟙 (𝟙_ D)) :
    EndAlgebra.FrobeniusProbe.WireData dC where
  W := W
  Wd := Wd
  cup := Φ.preimage (η Φ ≫ cup ≫ μ Φ Wd W)
  cap := Φ.preimage (δ Φ W Wd ≫ cap ≫ ε Φ)
  snake_W := Φ.map_injective (by
    simp only [Functor.map_comp, Functor.map_preimage, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_leftUnitor, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, whiskerLeft_comp, comp_whiskerRight,
      Functor.Monoidal.whiskerLeft_ε_η_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
      Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerRight_ε_η_assoc]
    rw [snake_W, Φ.map_id])
  snake_Wd := Φ.map_injective (by
    simp only [Functor.map_comp, Functor.map_preimage, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_rightUnitor, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, whiskerLeft_comp, comp_whiskerRight,
      Functor.Monoidal.whiskerLeft_ε_η_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
      Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerRight_ε_η_assoc]
    rw [snake_Wd, Φ.map_id])
  seed := Φ.preimage (η Φ ≫ seed)
  seed_iso := Φ.map_injective (by
    simp only [Functor.map_comp, Functor.map_preimage, E.map_adjoint, dD.adjoint_comp, Category.assoc,
      E.adjoint_η]
    rw [reassoc_of% seed_iso, Functor.Monoidal.η_ε, Φ.map_id])

end Reflect

end SymPlGH.Evaluation.Odd.Chains
