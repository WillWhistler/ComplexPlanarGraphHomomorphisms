module

public import SymPlGH.Literature.CompactOpeningFunctor

/-!
# Tensor comparison for a change of ambient category

The tensor comparison of the ambient functor also compares the
compact openings when it intertwines the two sector passages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)

universe uS vS uC vC uD vD

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]
variable (K : C ⥤ D) [K.Monoidal] [K.Additive] [K.Linear ℂ]
variable (J : S ⥤ Center C) [J.Braided] (J' : S ⥤ Center D) [J'.Braided]
  (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

local notation "IC" => centralImage J
local notation "ID" => centralImage J'

variable (τ : centralImage J' ≅ centralImage J ⋙ K)

set_option maxHeartbeats 600000 in
include K J J' τ in
/-- Compatibility of the central sector passage with the ambient functor. -/
def PreservesSectorPassage : Prop :=
  ∀ (A : S) (Z : C),
    (centralPassage J' A (K.obj Z)).hom ≫ K.obj Z ◁ τ.hom.app A ≫ μ K Z ((IC).obj A) =
      τ.hom.app A ▷ K.obj Z ≫ μ K ((IC).obj A) Z ≫ K.map (centralPassage J A Z).hom

variable {J J' F}
variable {X Y : C}

private theorem mapCoefficient_rightWhisker (Z : C) {A : S} (s : (IC).obj A ⊗ X ⟶ Y) :
    rightCoefficient (K.obj Z) (mapCoefficient K τ s) ≫ μ K Y Z =
      (ID).obj A ◁ μ K X Z ≫ mapCoefficient K τ (rightCoefficient Z s) := by
  let a : (ID).obj A ⟶ K.obj ((IC).obj A) := τ.hom.app A
  simp only [rightCoefficient, mapCoefficient, Functor.map_comp, comp_whiskerRight, Category.assoc]
  change _ ≫ a ▷ K.obj X ▷ K.obj Z ≫ _ = _ ≫ a ▷ (K.obj (X ⊗ Z)) ≫ _
  rw [Functor.LaxMonoidal.μ_natural_left,
    ← associator_inv_naturality_left_assoc a, ← Functor.LaxMonoidal.associativity_inv_assoc,
    ← whisker_exchange_assoc a (μ K X Z)]

variable (passage : PreservesSectorPassage (K := K) (J := J) (J' := J') τ)

include passage in
private theorem mapCoefficient_leftWhisker (Z : C) {A : S} (s : (IC).obj A ⊗ X ⟶ Y) :
    leftCoefficient J' (K.obj Z) (mapCoefficient K τ s) ≫ μ K Z Y =
      (ID).obj A ◁ μ K Z X ≫ mapCoefficient K τ (leftCoefficient J Z s) := by
  let a : (ID).obj A ⟶ K.obj ((IC).obj A) := τ.hom.app A
  have pass := passage A Z
  change (centralPassage J' A (K.obj Z)).hom ≫ K.obj Z ◁ a ≫ μ K Z ((IC).obj A) =
    a ▷ K.obj Z ≫ μ K ((IC).obj A) Z ≫ K.map (centralPassage J A Z).hom at pass
  simp only [leftCoefficient, leftRoute, mapCoefficient, Functor.map_comp, whiskerLeft_comp, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_right, ← associator_naturality_middle_assoc (K.obj Z) a,
    ← Functor.LaxMonoidal.associativity_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, Category.assoc, pass]
  simp only [comp_whiskerRight, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_left_assoc,
    ← associator_inv_naturality_left_assoc a, ← Functor.LaxMonoidal.associativity_inv_assoc,
    ← whisker_exchange_assoc a (μ K Z X)]

set_option maxHeartbeats 600000 in
/-- The opened functor is compatible with right whiskering. -/
theorem mapHom_rightWhisker (Z : C) (f : Hom (IC) F X Y) :
    comp (I := ID) (F := F) (rightWhisker (K.obj Z) (mapHom K τ f)) (source (μ K Y Z)) =
      comp (I := ID) (F := F) (source (μ K X Z)) (mapHom K τ (rightWhisker Z f)) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    simp only [mapHom_of, rightWhisker_of, comp_of_source, comp_source_of]
    exact congrArg (fun t => of A t x) (mapCoefficient_rightWhisker K τ Z s)

set_option maxHeartbeats 600000 in
include passage in
/-- The opened functor is compatible with left whiskering. -/
theorem mapHom_leftWhisker (Z : C) (f : Hom (IC) F X Y) :
    comp (I := ID) (F := F) (leftWhisker J' (K.obj Z) (mapHom K τ f)) (source (μ K Z Y)) =
      comp (I := ID) (F := F) (source (μ K Z X)) (mapHom K τ (leftWhisker J Z f)) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    simp only [mapHom_of, leftWhisker_of, comp_of_source, comp_source_of]
    exact congrArg (fun t => of A t x) (mapCoefficient_leftWhisker K τ passage Z s)

section Monoidal

variable [hτ : NatTrans.IsMonoidal τ.hom]
variable (J J' F)

/-- The monoidal structure on `Opened (IC) F`. -/
noncomputable local instance openingFunctorSourceMonoidal : MonoidalCategory (Opened (IC) F) := monoidalOpened J F
/-- The monoidal structure on `Opened (ID) F`. -/
noncomputable local instance openingFunctorTargetMonoidal : MonoidalCategory (Opened (ID) F) := monoidalOpened J' F

local notation "G" => mapOpened (IC) (ID) K τ F

set_option maxHeartbeats 1000000 in
/-- The ambient comparison induces a strong monoidal functor between
the two algebraic compact openings. -/
@[instance_reducible]
def mapOpenedMonoidal (passage : PreservesSectorPassage (K := K) (J := J) (J' := J') τ) : (G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (F := (G))
    { εIso := (inclusion (ID) F).mapIso (Functor.Monoidal.εIso K)
      μIso := fun X Y => (inclusion (ID) F).mapIso
        (Functor.Monoidal.μIso K (show C from X) (show C from Y))
      μIso_hom_natural_left := by
        intro X Y f Z
        exact mapHom_rightWhisker K τ (show C from Z) f
      μIso_hom_natural_right := by
        intro X Y Z f
        exact mapHom_leftWhisker K τ passage (show C from Z) f
      associativity := by
        intro X Y Z
        let x : C := X
        let y : C := Y
        let z : C := Z
        change comp (I := ID) (F := F) (rightWhisker (K.obj z) (source (μ K x y)))
          (comp (source (μ K (x ⊗ y) z)) (mapHom K τ (source (α_ x y z).hom))) =
            comp (source (α_ (K.obj x) (K.obj y) (K.obj z)).hom)
              (comp (leftWhisker J' (K.obj x) (source (μ K y z))) (source (μ K x (y ⊗ z))))
        simp only [mapHom_source, rightWhisker_source, leftWhisker_source, source_comp]
        exact congrArg (source (I := ID) (F := F)) (Functor.LaxMonoidal.associativity K x y z)
      left_unitality := by
        intro X
        let x : C := X
        change source (I := ID) (F := F) (λ_ (K.obj x)).hom =
          comp (rightWhisker (K.obj x) (source (ε K)))
            (comp (source (μ K (𝟙_ C) x)) (mapHom K τ (source (λ_ x).hom)))
        simp only [mapHom_source, rightWhisker_source, source_comp]
        exact congrArg (source (I := ID) (F := F)) (Functor.LaxMonoidal.left_unitality K x)
      right_unitality := by
        intro X
        let x : C := X
        change source (I := ID) (F := F) (ρ_ (K.obj x)).hom =
          comp (leftWhisker J' (K.obj x) (source (ε K)))
            (comp (source (μ K x (𝟙_ C))) (mapHom K τ (source (ρ_ x).hom)))
        simp only [mapHom_source, leftWhisker_source, source_comp]
        exact congrArg (source (I := ID) (F := F)) (Functor.LaxMonoidal.right_unitality K x) }

end Monoidal

end SymPlGH.CompactOpening
