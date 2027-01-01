module

public import SymPlGH.Literature.CompactOpeningDaggerComposition
public import SymPlGH.Literature.CompactOpeningDaggerDuality
public import SymPlGH.Literature.CompactOpeningMonoidal

/-!
# Source arrows and whiskering under the compact adjoint

A right whisker preserves the cap formula by monoidal coherence.
For a left whisker the evaluation is central, so its passage
cancels the inverse passage on one leg and moves to the dual leg.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (η)

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {I : S ⥤ C} [I.Monoidal]

variable {J : S ⥤ Center C} [J.Monoidal]

local notation "IC" => centralImage J

private theorem centralCap_comm {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) (W : C) :
    transportedCap (I := IC) cap ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv =
      (α_ ((IC).obj A) ((IC).obj B) W).hom ≫ (IC).obj A ◁ (centralPassage J B W).hom ≫
        (α_ ((IC).obj A) W ((IC).obj B)).inv ≫ (centralPassage J A W).hom ▷ (IC).obj B ≫
        (α_ W ((IC).obj A) ((IC).obj B)).hom ≫ W ◁ transportedCap (I := IC) cap := by
  let c := μ J A B ≫ J.map cap ≫ η J
  have read : transportedCap (I := IC) cap = c.f := by
    simp only [transportedCap, centralImage, Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_η,
      Center.forget_μ, Center.forget_η, Functor.comp_map]
    erw [Category.id_comp, Category.comp_id]
    rfl
  rw [read]
  have law := c.comm W
  change c.f ▷ W ≫ (λ_ W ≪≫ (ρ_ W).symm).hom =
    (α_ ((IC).obj A) ((IC).obj B) W ≪≫ whiskerLeftIso ((IC).obj A) (centralPassage J B W) ≪≫
      (α_ ((IC).obj A) W ((IC).obj B)).symm ≪≫ whiskerRightIso (centralPassage J A W) ((IC).obj B) ≪≫
        α_ W ((IC).obj A) ((IC).obj B)).hom ≫ W ◁ c.f at law
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at law
  exact law

private theorem centralCap_slide {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) (W : C) :
    ((IC).obj A ◁ (centralPassage J B W).inv) ⊗≫ (transportedCap (I := IC) cap ▷ W) ⊗≫ (λ_ W).hom =
      𝟙 _ ⊗≫ ((centralPassage J A W).hom ▷ (IC).obj B) ⊗≫ W ◁ transportedCap (I := IC) cap ⊗≫ (ρ_ W).hom := by
  calc
    _ = ((IC).obj A ◁ (centralPassage J B W).inv) ⊗≫
        (transportedCap (I := IC) cap ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv) ≫ (ρ_ W).hom := by
      simp only [monoidalComp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      monoidal
    _ = (((IC).obj A ◁ (centralPassage J B W).inv) ≫ ((IC).obj A ◁ (centralPassage J B W).hom)) ⊗≫
        ((centralPassage J A W).hom ▷ (IC).obj B) ⊗≫ W ◁ transportedCap (I := IC) cap ⊗≫ (ρ_ W).hom := by
      rw [centralCap_comm]
      simp only [monoidalComp, Category.assoc]
      monoidal
    _ = _ := by rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

variable [Preadditive S] [Linear ℂ S] [RightRigidCategory S]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal] {dS : ComplexDagger S}
variable (d : MonoidalDagger C) (V : ConjugateFibre F dS)
  (preserves : ∀ {A B : S} (f : A ⟶ B), d.adjoint (I.map f) = I.map (dS.adjoint f))
variable {X Y Z : C}

/-- The opened adjoint of `comp f (source g)` is `comp (source (d.adjoint g)) (openedAdjoint f)`:
    precomposing with a source morphism becomes postcomposing with its adjoint. -/
theorem openedAdjoint_comp_of_source (f : Hom I F X Y) (g : Y ⟶ Z) :
    openedAdjoint d V preserves (comp f (source g)) =
      comp (source (d.adjoint g)) (openedAdjoint d V preserves f) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | pure A s x =>
    rw [comp_of_source, openedAdjoint_of, openedAdjoint_of, comp_source_of, d.adjoint_comp]
    congr 1
    simp only [capCoefficient, whiskerLeft_comp, Category.assoc]

/-- If the opened adjoint fixes the source of every identity, then the opened adjoint of `source f`
    is `source (d.adjoint f)`. -/
theorem openedAdjoint_source
    (idAdjoint : ∀ X : C, openedAdjoint d V preserves (source (𝟙 X)) = source (𝟙 X)) (f : X ⟶ Y) :
    openedAdjoint d V preserves (source f) = source (d.adjoint f) := by
  have h := openedAdjoint_comp_of_source d V preserves (source (𝟙 X)) f
  rwa [id_comp, idAdjoint, comp_id] at h

omit [F.LaxMonoidal] in
/-- The opened adjoint commutes with right whiskering by `W`. -/
theorem openedAdjoint_rightWhisker (W : C) (f : Hom I F X Y) :
    openedAdjoint d V preserves (rightWhisker W f) =
      rightWhisker W (openedAdjoint d V preserves f) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | pure A s x =>
    rw [rightWhisker_of, openedAdjoint_of, openedAdjoint_of, rightWhisker_of]
    congr 1
    have h : d.adjoint (α_ (I.obj A) X W).inv = (α_ (I.obj A) X W).hom := by
      rw [← d.adjoint_associator, d.adjoint_adjoint]
    simp only [capCoefficient, d.adjoint_comp, d.adjoint_whiskerRight, h,
      whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal

variable (centralPreserves : ∀ {A B : S} (f : A ⟶ B),
  d.adjoint ((centralImage J).map f) = (centralImage J).map (dS.adjoint f))
omit [F.LaxMonoidal] in
/-- If the central passage isomorphisms are unitary (adjoint of the hom is the inverse), then the
    opened adjoint commutes with left whiskering by `W`. -/
theorem openedAdjoint_leftWhisker
    (passageUnitary : ∀ (A : S) (W : C), d.adjoint (centralPassage J A W).hom = (centralPassage J A W).inv)
    (W : C) (f : Hom (IC) F X Y) :
    openedAdjoint (I := IC) (F := F) (X := W ⊗ X) (Y := W ⊗ Y) d V centralPreserves
        (leftWhisker J W f) =
      leftWhisker J W (openedAdjoint (I := IC) (F := F) (X := X) (Y := Y) d V centralPreserves f) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, hf, hf']
  | pure A s x =>
    rw [leftWhisker_of, openedAdjoint_of, openedAdjoint_of, leftWhisker_of]
    congr 1
    have h : d.adjoint (α_ ((IC).obj A) W X).inv = (α_ ((IC).obj A) W X).hom := by
      rw [← d.adjoint_associator, d.adjoint_adjoint]
    simp only [leftCoefficient, leftRoute, capCoefficient, d.adjoint_comp, d.adjoint_whiskerRight,
      d.adjoint_whiskerLeft, d.adjoint_associator, passageUnitary, h, whiskerLeft_comp, Category.assoc]
    let a := transportedCap (I := IC) (ε_ A (Aᘁ))
    calc
      _ = 𝟙 _ ⊗≫ ((IC).obj (Aᘁ) ◁ W ◁ d.adjoint s) ⊗≫
          (((IC).obj (Aᘁ) ◁ (centralPassage J A W).inv) ⊗≫ (a ▷ W) ⊗≫ (λ_ W).hom) ▷ X ⊗≫ 𝟙 _ := by
        simp only [monoidalComp, comp_whiskerRight, a]
        monoidal
      _ = 𝟙 _ ⊗≫ (((IC).obj (Aᘁ) ⊗ W) ◁ d.adjoint s ≫
          (centralPassage J (Aᘁ) W).hom ▷ ((IC).obj A ⊗ X)) ⊗≫ W ◁ (a ▷ X) ⊗≫ 𝟙 _ := by
        have slide : (((IC).obj (Aᘁ) ◁ (centralPassage J A W).inv) ⊗≫ (a ▷ W) ⊗≫ (λ_ W).hom) =
            𝟙 _ ⊗≫ ((centralPassage J (Aᘁ) W).hom ▷ (IC).obj A) ⊗≫ W ◁ a ⊗≫ (ρ_ W).hom :=
          centralCap_slide (J := J) (ε_ A (Aᘁ)) W
        rw [slide]
        simp only [a, monoidalComp, comp_whiskerRight]
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        simp only [monoidalComp, a]
        monoidal

end SymPlGH.CompactOpening
