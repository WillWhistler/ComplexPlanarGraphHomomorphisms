module

public import SymPlGH.Literature.CompactOpeningLeftWhiskerCoherence
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tensor interchange in the compact opening

The central passage exchanges the two sector legs. Balancing over
their source braiding gives the interchange law on the coend.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal (δ)
open Functor.LaxMonoidal (μ)

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) [J.Braided] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]

local notation "IC" => centralImage J

private theorem tensorator_crossing (B A : S) :
    δ (IC) B A ≫ (centralPassage J B ((IC).obj A)).hom = (IC).map (β_ B A).hom ≫ δ (IC) A B := by
  have law : δ J B A ≫ (β_ (J.obj B) (J.obj A)).hom = J.map (β_ B A).hom ≫ δ J A B := by
    rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [centralImage_δ, centralImage_δ]
  exact congrArg Center.Hom.f law

omit [MonoidalCategory S] [BraidedCategory S] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [J.Braided] in
private theorem centralPassage_naturality (A : S) {W U : C} (f : W ⟶ U) :
    (IC).obj A ◁ f ≫ (centralPassage J A U).hom = (centralPassage J A W).hom ≫ f ▷ (IC).obj A :=
  (J.obj A).2.naturality f

private theorem fibre_crossing (B A : S) (y : F.obj B) (x : F.obj A) :
    F.map (β_ B A).hom (μ F B A (y ⊗ₜ[ℂ] x)) = μ F A B (x ⊗ₜ[ℂ] y) :=
  congrArg (fun k : F.obj B ⊗ F.obj A ⟶ F.obj (A ⊗ B) => k (y ⊗ₜ[ℂ] x))
    (Functor.LaxBraided.braided (F := F) B A)

private theorem crossed_coefficient {A B : S} {X Y U V : C}
    (s : (IC).obj A ⊗ X ⟶ Y) (t : (IC).obj B ⊗ U ⟶ V) :
    compositionCoefficient (rightCoefficient U s) (leftCoefficient J Y t) =
      ((IC).map (β_ B A).hom ▷ (X ⊗ U)) ≫
        compositionCoefficient (leftCoefficient J X t) (rightCoefficient V s) := by
  simp only [compositionCoefficient, rightCoefficient, leftCoefficient, leftRoute, whiskerLeft_comp,
    Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ δ (IC) B A ▷ (X ⊗ U) ⊗≫
        (((IC).obj B ◁ s) ≫ (centralPassage J B Y).hom) ▷ U ⊗≫ Y ◁ t := by
      simp only [monoidalComp, comp_whiskerRight]
      monoidal
    _ = 𝟙 _ ⊗≫ δ (IC) B A ▷ (X ⊗ U) ⊗≫
        (centralPassage J B ((IC).obj A ⊗ X)).hom ▷ U ⊗≫ (s ⊗ₘ t) := by
      rw [centralPassage_naturality, tensorHom_def]
      simp only [monoidalComp, comp_whiskerRight]
      monoidal
    _ = 𝟙 _ ⊗≫ (δ (IC) B A ≫ (centralPassage J B ((IC).obj A)).hom) ▷ (X ⊗ U) ⊗≫
        ((IC).obj A ◁ (centralPassage J B X).hom) ▷ U ⊗≫ (s ⊗ₘ t) := by
      rw [centralPassage_tensor]
      simp only [monoidalComp, comp_whiskerRight]
      monoidal
    _ = _ := by
      rw [tensorator_crossing, tensorHom_def']
      simp only [monoidalComp, comp_whiskerRight]
      monoidal

/-- Tensoring coend arrows is independent of the order of the two whiskered factors. -/
theorem whisker_interchange {X Y U V : C} (f : Hom (IC) F X Y) (g : Hom (IC) F U V) :
    comp (rightWhisker U f) (leftWhisker J Y g) =
      comp (leftWhisker J X g) (rightWhisker V f) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | pure A s x =>
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
    | pure B t y =>
      rw [leftWhisker_of, leftWhisker_of, rightWhisker_of (I := IC), rightWhisker_of (I := IC)]
      change comp (of A (rightCoefficient U s) x) (of B (leftCoefficient J Y t) y) =
        comp (of B (leftCoefficient J X t) y) (of A (rightCoefficient V s) x)
      simp only [comp_of, compPure, crossed_coefficient J, of_balance, fibre_crossing]

end SymPlGH.CompactOpening
