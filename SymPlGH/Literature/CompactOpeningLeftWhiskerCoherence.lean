module

public import SymPlGH.Literature.CompactOpeningRightWhiskerCoherence

/-!
# Unit and associator coherence for the central passage

The half-braiding axiom gives the left and middle associator identities.
The half-braiding at the monoidal unit is forced by the same axiom.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal (η δ)

universe uS vS uC vC

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]

private theorem passage_at_unit {T : C} (b : HalfBraiding T) :
    (b.β (𝟙_ C)).hom = (ρ_ T).hom ≫ (λ_ T).inv := by
  let p := (b.β (𝟙_ C)).hom
  have law : p = (T ◁ (λ_ (𝟙_ C)).inv) ≫ (b.β ((𝟙_ C) ⊗ (𝟙_ C))).hom ≫ (λ_ (𝟙_ C)).hom ▷ T := by
    rw [← b.naturality, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have repeated : p = p ≫ (λ_ T).hom ≫ (ρ_ T).inv ≫ p := by
    refine law.trans ?_
    rw [b.monoidal]
    dsimp only [p]
    monoidal
  have equal : (λ_ T).hom ≫ (ρ_ T).inv ≫ p = 𝟙 _ :=
    (cancel_epi p).mp (by simpa only [Category.comp_id] using repeated.symm)
  apply (cancel_epi ((λ_ T).hom ≫ (ρ_ T).inv)).mp
  rw [Category.assoc, equal]
  simp

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) [J.OplaxMonoidal] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal]
variable {X Y : C}

local notation "IC" => centralImage J

omit [MonoidalCategory S] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [J.OplaxMonoidal] in
/-- The central passage at the unit is given by the unitors. -/
theorem centralPassage_unit (A : S) :
    (centralPassage J A (𝟙_ C)).hom = (ρ_ ((IC).obj A)).hom ≫ (λ_ ((IC).obj A)).inv :=
  passage_at_unit (J.obj A).2

omit [MonoidalCategory S] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [J.OplaxMonoidal] in
/-- The central passage of `A` through `W ⊗ U` is the passage through `W`, then through `U`,
    conjugated by associators. -/
theorem centralPassage_tensor (A : S) (W U : C) :
    (centralPassage J A (W ⊗ U)).hom =
      (α_ ((IC).obj A) W U).inv ≫ (centralPassage J A W).hom ▷ U ≫
        (α_ W ((IC).obj A) U).hom ≫ W ◁ (centralPassage J A U).hom ≫ (α_ W U ((IC).obj A)).inv :=
  (J.obj A).2.monoidal W U

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem passage_counit (W : C) :
    (centralPassage J (𝟙_ S) W).hom ≫ W ◁ η (IC) = η (IC) ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv := by
  have h := ((η J).comm W).symm
  have read : η (IC) = (η J).f := by
    simp only [centralImage, Functor.OplaxMonoidal.comp_η, Center.forget_η]
    exact Category.comp_id _
  rw [read]
  exact h

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The cotensorator of the central image at `B` and `A` is the underlying map of the cotensorator
    of `J`. -/
theorem centralImage_δ (B A : S) : δ (IC) B A = (δ J B A).f := by
  simp only [centralImage, Functor.OplaxMonoidal.comp_δ, Center.forget_δ]
  exact Category.comp_id _

private theorem passage_tensorator (B A : S) (W : C) :
    (centralPassage J (B ⊗ A) W).hom ≫ W ◁ δ (IC) B A =
      δ (IC) B A ▷ W ≫ (α_ ((IC).obj B) ((IC).obj A) W).hom ≫
        (IC).obj B ◁ (centralPassage J A W).hom ≫
        (α_ ((IC).obj B) W ((IC).obj A)).inv ≫
        (centralPassage J B W).hom ▷ (IC).obj A ≫ (α_ W ((IC).obj B) ((IC).obj A)).hom := by
  rw [centralImage_δ]
  exact ((δ J B A).comm W).symm

private theorem leftCoefficient_comp (W : C) {A B : S} {Z : C}
    (s : (IC).obj A ⊗ X ⟶ Y) (t : (IC).obj B ⊗ Y ⟶ Z) :
    leftCoefficient J W (compositionCoefficient s t) =
      compositionCoefficient (leftCoefficient J W s) (leftCoefficient J W t) := by
  simp only [leftCoefficient, leftRoute, compositionCoefficient, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, passage_tensorator]
  simp only [comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (δ (IC) B A ▷ (W ⊗ X)) ⊗≫
        ((IC).obj B ◁ (centralPassage J A W).hom) ▷ X ⊗≫
        ((centralPassage J B W).hom ⊗ₘ s) ⊗≫ W ◁ t := by
      rw [tensorHom_def]
      simp only [monoidalComp]
      monoidal
    _ = _ := by
      rw [tensorHom_def']
      simp only [monoidalComp]
      monoidal

/-- Left whiskering preserves composition. -/
theorem leftWhisker_comp (W : C) {Z : C} (f : Hom (IC) F X Y) (g : Hom (IC) F Y Z) :
    leftWhisker J W (comp f g) = comp (leftWhisker J W f) (leftWhisker J W g) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | pure A s x =>
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, hg, hg']
    | pure B t y =>
      simp only [comp_of, compPure, leftWhisker_of, leftCoefficient_comp]

/-- Left whiskering a source arrow gives the source arrow of the whiskered map. -/
theorem leftWhisker_source (W : C) (f : X ⟶ Y) :
    leftWhisker J W (source (I := IC) (F := F) f) = source (W ◁ f) := by
  rw [source, leftWhisker_of]
  change of (I := IC) (𝟙_ S) (leftCoefficient J W (sourceCoefficient f)) _ =
    of (I := IC) (𝟙_ S) (sourceCoefficient (W ◁ f)) _
  congr 1
  simp only [leftCoefficient, leftRoute, sourceCoefficient, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    passage_counit, comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- Left whiskering by the unit is the unitor conjugate. -/
theorem leftWhisker_unit (f : Hom (IC) F X Y) :
    comp (leftWhisker J (𝟙_ C) f) (source (λ_ Y).hom) = comp (source (λ_ X).hom) f := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    rw [leftWhisker_of, comp_of_source, comp_source_of]
    congr 1
    simp only [leftCoefficient, leftRoute, centralPassage_unit, comp_whiskerRight, Category.assoc]
    rw [leftUnitor_naturality]
    monoidal

/-- Left whiskering by a tensor product is iterated left whiskering. -/
theorem leftWhisker_assoc (W U : C) (f : Hom (IC) F X Y) :
    comp (leftWhisker J (W ⊗ U) f) (source (α_ W U Y).hom) =
      comp (source (α_ W U X).hom) (leftWhisker J W (leftWhisker J U f)) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    simp only [leftWhisker_of, comp_of_source, comp_source_of]
    congr 1
    simp only [leftCoefficient, leftRoute, centralPassage_tensor, comp_whiskerRight,
      whiskerLeft_comp, Category.assoc]
    monoidal

/-- Left and right whiskering commute up to the associator. -/
theorem leftRightWhisker_assoc (W U : C) (f : Hom (IC) F X Y) :
    comp (rightWhisker U (leftWhisker J W f)) (source (α_ W Y U).hom) =
      comp (source (α_ W X U).hom) (leftWhisker J W (rightWhisker U f)) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    simp only [leftWhisker_of, rightWhisker_of, comp_of_source, comp_source_of]
    congr 1
    simp only [leftCoefficient, leftRoute, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    monoidal

end SymPlGH.CompactOpening
