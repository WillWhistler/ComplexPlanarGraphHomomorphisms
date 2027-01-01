module

public import SymPlGH.Literature.CompactOpeningTensorInterchange

/-!
# The monoidal algebraic compact opening

The coend has the original tensor product on objects. On arrows,
its tensor is the bilinear whiskering operation, with the original
associator and unitors transported through the inclusion.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

local notation "IC" => centralImage J

variable {F}

/-- The tensor product of arrows is compatible with composition. -/
theorem tensorArrow_comp {X Y Z U V W : C}
    (f : Hom (IC) F X Y) (g : Hom (IC) F U V) (h : Hom (IC) F Y Z) (k : Hom (IC) F V W) :
    comp (tensorArrow J f g) (tensorArrow J h k) = tensorArrow J (comp f h) (comp g k) := by
  simp only [tensorArrow, LinearMap.mk₂_apply, rightWhisker_comp, leftWhisker_comp, comp_assoc]
  rw [← comp_assoc (leftWhisker J Y g), ← whisker_interchange J h g, comp_assoc]

/-- The tensor of arrows is associative up to the associator. -/
theorem tensorArrow_assoc {X Y U V W Z : C}
    (f : Hom (IC) F X Y) (g : Hom (IC) F U V) (h : Hom (IC) F W Z) :
    comp (tensorArrow J (tensorArrow J f g) h) (source (α_ Y V Z).hom) =
      comp (source (α_ X U W).hom) (tensorArrow J f (tensorArrow J g h)) := by
  simp only [tensorArrow, LinearMap.mk₂_apply, rightWhisker_comp, leftWhisker_comp,
    comp_assoc, leftWhisker_assoc]
  rw [← comp_assoc (rightWhisker W (leftWhisker J Y g)), leftRightWhisker_assoc, comp_assoc,
    ← comp_assoc (rightWhisker W (rightWhisker U f)), rightWhisker_assoc]
  simp only [comp_assoc]

/-- The tensor product of source arrows is the source arrow of the tensor product. -/
theorem tensorArrow_source {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V) :
    tensorArrow J (source (I := IC) (F := F) f) (source g) = source (f ⊗ₘ g) := by
  simp only [tensorArrow, LinearMap.mk₂_apply, rightWhisker_source, leftWhisker_source, source_comp, tensorHom_def]

variable (F)

/-- The compact algebraic opening with tensor induced by the central image and the fibre. -/
@[instance_reducible]
noncomputable def monoidalOpened : MonoidalCategory (Opened (IC) F) where
  tensorObj X Y := MonoidalCategoryStruct.tensorObj (C := C) X Y
  tensorHom f g := tensorArrow J f g
  whiskerLeft X _ _ f := leftWhisker J (show C from X) f
  whiskerRight f X := rightWhisker (show C from X) f
  tensorUnit := 𝟙_ C
  associator X Y Z := (inclusion (IC) F).mapIso (α_ (show C from X) (show C from Y) (show C from Z))
  leftUnitor X := (inclusion (IC) F).mapIso (λ_ (show C from X))
  rightUnitor X := (inclusion (IC) F).mapIso (ρ_ (show C from X))
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    change tensorArrow J (source (F := F) (𝟙 (show C from X))) (source (𝟙 (show C from Y))) = _
    rw [tensorArrow_source, id_tensorHom_id]
    rfl
  tensorHom_comp_tensorHom f g h k := tensorArrow_comp J f g h k
  whiskerLeft_id X Y := by
    change leftWhisker J (show C from X) (source (F := F) (𝟙 (show C from Y))) = _
    rw [leftWhisker_source, whiskerLeft_id]
    rfl
  id_whiskerRight X Y := by
    change rightWhisker (show C from Y) (source (I := IC) (F := F) (𝟙 (show C from X))) = _
    rw [rightWhisker_source, id_whiskerRight]
    rfl
  associator_naturality f g h := tensorArrow_assoc J f g h
  leftUnitor_naturality f := leftWhisker_unit J f
  rightUnitor_naturality f := rightWhisker_unit f
  pentagon W X Y Z := by
    let w : C := W
    let x : C := X
    let y : C := Y
    let z : C := Z
    change comp (rightWhisker z (source (I := IC) (F := F) (α_ w x y).hom))
      (comp (source (α_ w (x ⊗ y) z).hom) (leftWhisker J w (source (α_ x y z).hom))) =
        comp (source (α_ (w ⊗ x) y z).hom) (source (α_ w x (y ⊗ z)).hom)
    simp only [rightWhisker_source, leftWhisker_source, source_comp, pentagon]
  triangle X Y := by
    let x : C := X
    let y : C := Y
    change comp (source (F := F) (α_ x (𝟙_ C) y).hom)
      (leftWhisker J x (source (λ_ y).hom)) = rightWhisker y (source (ρ_ x).hom)
    simp only [rightWhisker_source, leftWhisker_source, source_comp, triangle]

section

noncomputable local instance : MonoidalCategory (Opened (IC) F) := monoidalOpened J F

/-- The unit endomorphisms commute by monoidal interchange. -/
theorem unit_comp_comm (f g : Hom (IC) F (𝟙_ C) (𝟙_ C)) : comp f g = comp g f := by
  let U := 𝟙_ (Opened (IC) F)
  let a : U ⟶ U := f
  let b : U ⟶ U := g
  change a ≫ b = b ≫ a
  apply (cancel_epi (λ_ U).hom).mp
  have right : (a ▷ U) ≫ (λ_ U).hom = (λ_ U).hom ≫ a := by
    dsimp only [U]
    rw [unitors_equal]
    exact rightUnitor_naturality a
  have left : U ◁ b ≫ (λ_ U).hom = (λ_ U).hom ≫ b := leftUnitor_naturality b
  calc
    _ = (a ▷ U) ≫ (U ◁ b) ≫ (λ_ U).hom := by rw [left, ← Category.assoc (a ▷ U), right, Category.assoc]
    _ = (U ◁ b) ≫ (a ▷ U) ≫ (λ_ U).hom := (whisker_exchange_assoc a b _).symm
    _ = _ := by rw [right, ← Category.assoc (U ◁ b), left, Category.assoc]

/-- The opening whiskerings are additive. -/
theorem monoidal_opened_preadditive : MonoidalPreadditive (Opened (IC) F) where
  whiskerLeft_zero := fun {X Y Z} =>
    map_zero (leftWhisker J (F := F) (X := (show C from Y)) (Y := (show C from Z)) X)
  zero_whiskerRight := fun {X Y Z} =>
    map_zero (rightWhisker (I := IC) (F := F) (X := (show C from Y)) (Y := (show C from Z)) X)
  whiskerLeft_add := fun {X _ _} f g => map_add (leftWhisker J (F := F) (show C from X)) f g
  add_whiskerRight := fun {X _ _} f g => map_add (rightWhisker (I := IC) (F := F) (show C from X)) f g

local instance : MonoidalPreadditive (Opened (IC) F) := monoidal_opened_preadditive J F

/-- The opening whiskerings are complex linear. -/
theorem monoidal_opened_linear : MonoidalLinear ℂ (Opened (IC) F) where
  whiskerLeft_smul := fun X {_ _} r f => map_smul (leftWhisker J (F := F) (show C from X)) r f
  smul_whiskerRight := fun r {_ _} f X => map_smul (rightWhisker (I := IC) (F := F) (show C from X)) r f

/-- The original inclusion is strong monoidal with identity comparison maps. -/
@[instance_reducible]
noncomputable def inclusionMonoidal : (inclusion (IC) F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {_ _} f W => by
        erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact rightWhisker_source (I := IC) (F := F) W f
      μIso_hom_natural_right := fun {_ _} W f => by
        erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact leftWhisker_source J (F := F) W f
      associativity := fun X Y Z => by
        change comp (rightWhisker Z (source (I := IC) (F := F) (𝟙 (X ⊗ Y))))
          (comp (source (𝟙 ((X ⊗ Y) ⊗ Z))) (source (α_ X Y Z).hom)) =
          comp (source (α_ X Y Z).hom)
            (comp (leftWhisker J X (source (𝟙 (Y ⊗ Z)))) (source (𝟙 (X ⊗ (Y ⊗ Z)))))
        simp only [rightWhisker_source, leftWhisker_source, id_whiskerRight, whiskerLeft_id, id_comp, comp_id]
      left_unitality := fun X => by
        change source (I := IC) (F := F) (λ_ X).hom =
          comp (rightWhisker X (source (𝟙 (𝟙_ C))))
            (comp (source (𝟙 ((𝟙_ C) ⊗ X))) (source (λ_ X).hom))
        simp only [rightWhisker_source, id_whiskerRight, id_comp]
      right_unitality := fun X => by
        change source (I := IC) (F := F) (ρ_ X).hom =
          comp (leftWhisker J X (source (𝟙 (𝟙_ C))))
            (comp (source (𝟙 (X ⊗ (𝟙_ C)))) (source (ρ_ X).hom))
        simp only [leftWhisker_source, whiskerLeft_id, id_comp] }

end

end SymPlGH.CompactOpening
