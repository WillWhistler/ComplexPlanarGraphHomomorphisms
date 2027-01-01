module

public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Unitary monoidal functors into the bimodules as monoidal functors

Section 43 (the realization in bimodules over the reference).

A unitary monoidal functor into the bimodules over the reference (`BimFunctor`) is a faithful strong
monoidal functor of categories (`BimFunctor.toFunctor`, with its tensorator and unit), and conversely a
faithful, additive, `ℂ`-linear strong monoidal functor into the bimodules that preserves adjoints and has
unitary comparisons is one (`BimFunctor.ofFunctor`). So a realization composes with every strong monoidal functor that
kills no nonzero arrow, preserves adjoints and has unitary comparisons (`BimFunctor.comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimFunctor

variable (G : BimFunctor d F)

/-- The functor of a realization. -/
def toFunctor : C ⥤ BimCat F where
  obj := G.obj
  map f := G.map f
  map_id := G.map_id
  map_comp := G.map_comp

instance : G.toFunctor.Additive where
  map_add := map_add G.map _ _

instance : G.toFunctor.Linear ℂ where
  map_smul _ _ := map_smul G.map _ _

instance : G.toFunctor.Faithful where
  map_injective h := G.injective h

/-- The bimodule functor sends `f ▷ Z` to `G f ▷ G Z` conjugated by the tensor structure maps. -/
theorem map_whiskerRight' {X Y : C} (f : X ⟶ Y) (Z : C) :
    G.map (f ▷ Z) = (G.μ X Z).inv ≫ (G.map f ▷ G.obj Z) ≫ (G.μ Y Z).hom := by
  rw [← MonoidalCategory.tensorHom_id, G.map_tensor, G.map_id, MonoidalCategory.tensorHom_id]

/-- The bimodule functor sends `X ◁ f` to `G X ◁ G f` conjugated by the tensor structure maps. -/
theorem map_whiskerLeft' (X : C) {Y Z : C} (f : Y ⟶ Z) :
    G.map (X ◁ f) = (G.μ X Y).inv ≫ (G.obj X ◁ G.map f) ≫ (G.μ X Z).hom := by
  rw [← MonoidalCategory.id_tensorHom, G.map_tensor, G.map_id, MonoidalCategory.id_tensorHom]

/-- **A realization is a strong monoidal functor.** -/
def coreMonoidal : G.toFunctor.CoreMonoidal where
  εIso := G.ε
  μIso := G.μ
  μIso_hom_natural_left f X := by
    change (G.map f ▷ G.obj X) ≫ (G.μ _ X).hom = (G.μ _ X).hom ≫ G.map (f ▷ X)
    rw [G.map_whiskerRight', Iso.hom_inv_id_assoc]
  μIso_hom_natural_right X f := by
    change (G.obj X ◁ G.map f) ≫ (G.μ X _).hom = (G.μ X _).hom ≫ G.map (X ◁ f)
    rw [G.map_whiskerLeft', Iso.hom_inv_id_assoc]
  associativity X Y Z := by
    change ((G.μ X Y).hom ▷ G.obj Z) ≫ (G.μ (X ⊗ Y) Z).hom ≫ G.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ (G.obj X ◁ (G.μ Y Z).hom) ≫ (G.μ X (Y ⊗ Z)).hom
    rw [G.map_associator, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  left_unitality X := by
    change (λ_ (G.obj X)).hom = (G.ε.hom ▷ G.obj X) ≫ (G.μ _ X).hom ≫ G.map (λ_ X).hom
    rw [G.map_leftUnitor, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
  right_unitality X := by
    change (ρ_ (G.obj X)).hom = (G.obj X ◁ G.ε.hom) ≫ (G.μ X _).hom ≫ G.map (ρ_ X).hom
    rw [G.map_rightUnitor, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

instance : G.toFunctor.Monoidal := G.coreMonoidal.toMonoidal

/-- The tensorator of the monoidal functor is the forward tensorator. -/
theorem toFunctor_μ (X Y : C) : Functor.LaxMonoidal.μ G.toFunctor X Y = (G.μ X Y).hom := rfl

/-- The unit of the monoidal functor is the forward unit. -/
theorem toFunctor_ε : Functor.LaxMonoidal.ε G.toFunctor = G.ε.hom := rfl

/-- The monoidal functor commutes with adjoints. -/
theorem toFunctor_map_adjoint {X Y : C} (f : X ⟶ Y) :
    G.toFunctor.map (d.adjoint f) = adj (G.toFunctor.map f) := G.map_adjoint f

end BimFunctor

/-- **A faithful strong monoidal functor into the bimodules that preserves adjoints and has unitary
comparisons is a realization.** -/
def BimFunctor.ofFunctor (H : C ⥤ BimCat F) [H.Monoidal] [H.Additive] [H.Linear ℂ] [H.Faithful]
    (hadj : ∀ {X Y : C} (f : X ⟶ Y), H.map (d.adjoint f) = adj (H.map f))
    (hμ : ∀ X Y : C, adj (Functor.LaxMonoidal.μ H X Y) = Functor.OplaxMonoidal.δ H X Y) (hε : adj (Functor.LaxMonoidal.ε H) = Functor.OplaxMonoidal.η H) : BimFunctor d F where
  obj := H.obj
  map := H.mapLinearMap ℂ
  injective h := H.map_injective h
  map_id := H.map_id
  map_comp := H.map_comp
  map_adjoint := hadj
  μ := Functor.Monoidal.μIso H
  μ_unitary := hμ
  ε := Functor.Monoidal.εIso H
  ε_unitary := hε
  map_tensor f g := Functor.Monoidal.map_tensor H f g
  map_associator X Y Z := Functor.Monoidal.map_associator H X Y Z
  map_leftUnitor X := Functor.Monoidal.map_leftUnitor H X
  map_rightUnitor X := Functor.Monoidal.map_rightUnitor H X

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] {dD : MonoidalDagger D}

/-- **A realization composed with a faithful strong monoidal functor** that preserves adjoints and has
unitary comparisons. -/
def BimFunctor.comp (G : BimFunctor dD F) (Φ : C ⥤ D) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
    (hkill : ∀ {X Y : C} (f : X ⟶ Y), Φ.map f = 0 → f = 0) (hadj : ∀ {X Y : C} (f : X ⟶ Y), Φ.map (d.adjoint f) = dD.adjoint (Φ.map f))
    (hμ : ∀ X Y : C, dD.adjoint (Functor.LaxMonoidal.μ Φ X Y) = Functor.OplaxMonoidal.δ Φ X Y) (hε : dD.adjoint (Functor.LaxMonoidal.ε Φ) = Functor.OplaxMonoidal.η Φ) :
    BimFunctor d F :=
  haveI : Φ.Faithful := ⟨fun {X Y} {f g} h => sub_eq_zero.1 (hkill (f - g) (by rw [Φ.map_sub, h, sub_self]))⟩
  BimFunctor.ofFunctor (Φ ⋙ G.toFunctor)
    (fun f => by
      change G.toFunctor.map (Φ.map (d.adjoint f)) = adj (G.toFunctor.map (Φ.map f))
      rw [hadj, G.toFunctor_map_adjoint])
    (fun X Y => by
      rw [comp_μ, comp_δ, BimWordRealization.adj_comp, ← G.toFunctor_map_adjoint, hμ, G.toFunctor_μ]
      exact congrArg (G.toFunctor.map _ ≫ ·) (G.μ_unitary _ _))
    (by
      rw [comp_ε, comp_η, BimWordRealization.adj_comp, ← G.toFunctor_map_adjoint, hε, G.toFunctor_ε]
      exact congrArg (G.toFunctor.map _ ≫ ·) G.ε_unitary)

end SymPlGH.Decision.Spaces.Pair
