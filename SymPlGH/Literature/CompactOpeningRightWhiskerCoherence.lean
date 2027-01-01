module

public import SymPlGH.Literature.CompactOpeningWhiskering

/-!
# Right tensor coherence of the coend

Right whiskering keeps the sector leg on the left. Its unit,
composition, and associator identities follow before imposing any
condition on the central passage.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal (η δ)

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.OplaxMonoidal] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal]
variable {X Y Z : C}

/-- Right whiskering a source arrow gives the source arrow of the whiskered map. -/
theorem rightWhisker_source (W : C) (f : X ⟶ Y) :
    rightWhisker W (source (I := I) (F := F) f) = source (f ▷ W) := by
  rw [source, rightWhisker_of]
  change of (𝟙_ S) (rightCoefficient W (sourceCoefficient f)) _ = of (𝟙_ S) (sourceCoefficient (f ▷ W)) _
  congr 1
  simp only [rightCoefficient, sourceCoefficient, comp_whiskerRight]
  rw [← associator_inv_naturality_left_assoc, leftUnitor_tensor_hom_assoc]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem rightCoefficient_comp (W : C) {A B : S}
    (s : I.obj A ⊗ X ⟶ Y) (t : I.obj B ⊗ Y ⟶ Z) :
    rightCoefficient W (compositionCoefficient s t) =
      compositionCoefficient (rightCoefficient W s) (rightCoefficient W t) := by
  simp only [rightCoefficient, compositionCoefficient, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_assoc_assoc,
    pentagon_inv_hom_hom_hom_inv_assoc]

/-- Right whiskering preserves composition. -/
theorem rightWhisker_comp (W : C) (f : Hom I F X Y) (g : Hom I F Y Z) :
    rightWhisker W (comp f g) = comp (rightWhisker W f) (rightWhisker W g) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | pure A s x =>
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, hg, hg']
    | pure B t y =>
      simp only [comp_of, compPure, rightWhisker_of]
      change _ = compPure (rightCoefficient W s) x (rightCoefficient W t) y
      rw [compPure, ← rightCoefficient_comp]
      rfl

/-- Right whiskering by the unit is the unitor conjugate. -/
theorem rightWhisker_unit (f : Hom I F X Y) :
    comp (rightWhisker (𝟙_ C) f) (source (ρ_ Y).hom) = comp (source (ρ_ X).hom) f := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    rw [rightWhisker_of, comp_of_source, comp_source_of]
    congr 1
    rw [Category.assoc, rightUnitor_naturality, rightUnitor_tensor_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Right whiskering by a tensor product is iterated right whiskering. -/
theorem rightWhisker_assoc (W U : C) (f : Hom I F X Y) :
    comp (rightWhisker U (rightWhisker W f)) (source (α_ Y W U).hom) =
      comp (source (α_ X W U).hom) (rightWhisker (W ⊗ U) f) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | pure A s x =>
    simp only [rightWhisker_of, comp_of_source, comp_source_of, comp_whiskerRight, Category.assoc]
    congr 1
    rw [associator_naturality_left, pentagon_inv_inv_hom_hom_inv_assoc]

end SymPlGH.CompactOpening
