module

public import SymPlGH.Literature.CompactOpeningMonoidal

/-!
# Braiding in the compact algebraic opening

If the chosen central passage is the ambient braiding and its inverse is
the reverse ambient braiding, the original braiding is natural for the
coend arrows. The two hexagons then come from the original category.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) (F : S ⥤ ModuleCat.{0} ℂ)

local notation "IC" => centralImage J

omit [MonoidalCategory S] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- When the passage is the ambient braiding, trivial monodromy identifies
its inverse with the braiding in the other direction. -/
theorem reverseCentralPassage_of_trivialMonodromy (A : S) (Z : C)
    (forward : (centralPassage J A Z).hom = (β_ ((IC).obj A) Z).hom)
    (monodromy : (β_ ((IC).obj A) Z).hom ≫ (β_ Z ((IC).obj A)).hom = 𝟙 _) :
    (centralPassage J A Z).inv = (β_ Z ((IC).obj A)).hom := by
  apply (cancel_epi (centralPassage J A Z).hom).mp
  rw [Iso.hom_inv_id, forward, monodromy]

section Naturality

variable [J.OplaxMonoidal] [F.LaxMonoidal] {X Y : C}

/-- Naturality in the first variable uses the forward central passage. -/
theorem openedBraiding_naturality_left
    (passageForward : ∀ A Z, (centralPassage J A Z).hom = (β_ ((IC).obj A) Z).hom)
    (f : Hom IC F X Y) (Z : C) :
    comp (rightWhisker Z f) (source (β_ Y Z).hom) =
      comp (source (β_ X Z).hom) (leftWhisker J Z f) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    simp only [rightWhisker_of, leftWhisker_of, comp_of_source, comp_source_of]
    congr 1
    simp only [leftCoefficient, leftRoute, Category.assoc,
      BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom,
      passageForward, Iso.inv_hom_id_assoc]

/-- Naturality in the second variable uses the reverse central passage,
which cancels the passage appearing in the left whisker. -/
theorem openedBraiding_naturality_right
    (passageReverse : ∀ A Z, (centralPassage J A Z).inv = (β_ Z ((IC).obj A)).hom)
    (Z : C) (f : Hom IC F X Y) :
    comp (leftWhisker J Z f) (source (β_ Z Y).hom) =
      comp (source (β_ Z X).hom) (rightWhisker Z f) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    simp only [rightWhisker_of, leftWhisker_of, comp_of_source, comp_source_of]
    congr 1
    simp only [leftCoefficient, leftRoute, Category.assoc,
      BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom,
      Iso.hom_inv_id_assoc]
    rw [← passageReverse A Z, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]

end Naturality

section Braided

variable [BraidedCategory S] [J.Braided] [F.LaxBraided]

/-- The monoidal structure on `Opened IC F`. -/
local instance braidedOpeningMonoidalCategory : MonoidalCategory (Opened IC F) := monoidalOpened J F

/-- The monoidal opening is braided for a transparent central
passage. Its braiding consists of the original braiding isomorphisms. -/
@[instance_reducible]
def braidedOpened
    (passageForward : ∀ A Z, (centralPassage J A Z).hom = (β_ ((IC).obj A) Z).hom)
    (passageReverse : ∀ A Z, (centralPassage J A Z).inv = (β_ Z ((IC).obj A)).hom) :
    BraidedCategory (Opened IC F) where
  braiding X Y := (inclusion IC F).mapIso (β_ (show C from X) (show C from Y))
  braiding_naturality_left {_ _} f Z :=
    openedBraiding_naturality_left J F passageForward f (show C from Z)
  braiding_naturality_right Z {_ _} f :=
    openedBraiding_naturality_right J F passageReverse (show C from Z) f
  hexagon_forward X Y Z := by
    let X₀ : C := X
    let Y₀ : C := Y
    let Z₀ : C := Z
    change comp (source (I := IC) (F := F) (α_ X₀ Y₀ Z₀).hom)
      (comp (source (β_ X₀ (Y₀ ⊗ Z₀)).hom) (source (α_ Y₀ Z₀ X₀).hom)) =
      comp (rightWhisker Z₀ (source (β_ X₀ Y₀).hom))
        (comp (source (α_ Y₀ X₀ Z₀).hom) (leftWhisker J Y₀ (source (β_ X₀ Z₀).hom)))
    simpa only [rightWhisker_source, leftWhisker_source, source_comp] using
      congrArg (source (I := IC) (F := F)) (BraidedCategory.hexagon_forward X₀ Y₀ Z₀)
  hexagon_reverse X Y Z := by
    let X₀ : C := X
    let Y₀ : C := Y
    let Z₀ : C := Z
    change comp (source (I := IC) (F := F) (α_ X₀ Y₀ Z₀).inv)
      (comp (source (β_ (X₀ ⊗ Y₀) Z₀).hom) (source (α_ Z₀ X₀ Y₀).inv)) =
      comp (leftWhisker J X₀ (source (β_ Y₀ Z₀).hom))
        (comp (source (α_ X₀ Z₀ Y₀).inv) (rightWhisker Y₀ (source (β_ X₀ Z₀).hom)))
    simpa only [rightWhisker_source, leftWhisker_source, source_comp] using
      congrArg (source (I := IC) (F := F)) (BraidedCategory.hexagon_reverse X₀ Y₀ Z₀)

/-- The original inclusion into the transparent opening is braided, with
its identity tensor comparison maps. -/
@[instance_reducible]
def inclusionBraided
    (passageForward : ∀ A Z, (centralPassage J A Z).hom = (β_ ((IC).obj A) Z).hom)
    (passageReverse : ∀ A Z, (centralPassage J A Z).inv = (β_ Z ((IC).obj A)).hom) :
    letI := braidedOpened J F passageForward passageReverse
    (inclusion IC F).Braided :=
  letI := braidedOpened J F passageForward passageReverse
  { __ := inclusionMonoidal J F
    braided := fun X Y => by
      change comp (source (I := IC) (F := F) (𝟙 (X ⊗ Y))) (source (β_ X Y).hom) =
        comp (source (β_ X Y).hom) (source (𝟙 (Y ⊗ X)))
      simp only [id_comp, comp_id] }

end Braided

end SymPlGH.CompactOpening
