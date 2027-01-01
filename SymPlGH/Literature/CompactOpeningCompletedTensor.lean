module

public import SymPlGH.Literature.CompactOpeningMorphismCompletion
public import SymPlGH.Literature.CompactOpeningMaximalNorm

/-!
# Tensor on completed Hom spaces

A contractive whiskering extends to each completed Hom space. The
tensor is the composition of the two extended whiskerings. Naturality
and interchange hold on dense algebraic arrows and hence on all arrows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger

open CategoryTheory MonoidalCategory UniformSpace Completion

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
variable (d : ComplexDagger C)
  (bounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.SquareBound f r)
  (rows : ∀ X : C, RowState d X)

/-- The maximal Hilbert-representation norm as C⋆ norm data for completion. -/
def maximalCStarNorm : CStarNorm d where
  homNorm X Y := maximalAddGroupNorm d bounds (rows X) Y
  smul_le r f := (maximalNorm_smul.{u,v,v} d bounds r f).le
  comp_le f g := (maximalNorm_comp_le.{u,v,v} d bounds f g).trans_eq (mul_comm _ _)
  adjoint_isometry := maximalNorm_adjoint.{u,v,v} d
  cstar := maximalNorm_cstar.{u,v,v} d bounds

namespace CStarNorm

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d} (N : CStarNorm d)

/-- Tensoring by an object on either side is contractive for these norms. -/
class TensorContractive : Prop where
  left : ∀ (W : C) {X Y : C} (f : X ⟶ Y), N.homNorm (W ⊗ X) (W ⊗ Y) (W ◁ f) ≤ N.homNorm X Y f
  right : ∀ (W : C) {X Y : C} (f : X ⟶ Y), N.homNorm (X ⊗ W) (Y ⊗ W) (f ▷ W) ≤ N.homNorm X Y f

variable (H : N.TensorContractive) {X Y U V : C}

/-- Left whiskering extends by continuity. -/
def completedLeft (W : C) : Completion (N.AlgebraicHom X Y) →L[ℂ] Completion (N.AlgebraicHom (W ⊗ X) (W ⊗ Y)) :=
  ((show N.AlgebraicHom X Y →ₗ[ℂ] N.AlgebraicHom (W ⊗ X) (W ⊗ Y) from (tensorLeft W).mapLinearMap ℂ).mkContinuous
    1 (fun f => by rw [one_mul]; exact H.left W f)).completion

/-- Right whiskering extends by continuity. -/
def completedRight (W : C) : Completion (N.AlgebraicHom X Y) →L[ℂ] Completion (N.AlgebraicHom (X ⊗ W) (Y ⊗ W)) :=
  ((show N.AlgebraicHom X Y →ₗ[ℂ] N.AlgebraicHom (X ⊗ W) (Y ⊗ W) from (tensorRight W).mapLinearMap ℂ).mkContinuous
    1 (fun f => by rw [one_mul]; exact H.right W f)).completion

/-- Left whiskering on the completion extends left whiskering. -/
@[simp]
theorem completedLeft_embed (W : C) (f : X ⟶ Y) :
    N.completedLeft H W (N.embed f) = N.embed (W ◁ f) :=
  ContinuousLinearMap.completion_apply_coe _ (show N.AlgebraicHom X Y from f)

/-- Right whiskering on the completion extends right whiskering. -/
@[simp]
theorem completedRight_embed (W : C) (f : X ⟶ Y) :
    N.completedRight H W (N.embed f) = N.embed (f ▷ W) :=
  ContinuousLinearMap.completion_apply_coe _ (show N.AlgebraicHom X Y from f)

/-- The literal tensor uses the two completed whiskerings. -/
def completedTensor (f : Completion (N.AlgebraicHom X Y)) (g : Completion (N.AlgebraicHom U V)) :
    Completion (N.AlgebraicHom (X ⊗ U) (Y ⊗ V)) :=
  N.completedComp (N.completedRight H U f) (N.completedLeft H Y g)

/-- The tensor product on the completion extends the tensor product. -/
@[simp]
theorem completedTensor_embed (f : X ⟶ Y) (g : U ⟶ V) :
    N.completedTensor H (N.embed f) (N.embed g) = N.embed (f ⊗ₘ g) := by
  simp only [completedTensor, completedLeft_embed, completedRight_embed, completedComp_embed, tensorHom_def]

private theorem denseRange_embed (X Y : C) : DenseRange (N.embed (X := X) (Y := Y)) := by
  change DenseRange (Completion.coe' (α := N.AlgebraicHom X Y))
  exact Completion.denseRange_coe

theorem completedTensor_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
    (f : Completion (N.AlgebraicHom X₁ Y₁)) (g : Completion (N.AlgebraicHom X₂ Y₂))
    (f' : Completion (N.AlgebraicHom Y₁ Z₁)) (g' : Completion (N.AlgebraicHom Y₂ Z₂)) :
    N.completedComp (N.completedTensor H f g) (N.completedTensor H f' g') =
      N.completedTensor H (N.completedComp f f') (N.completedComp g g') := by
  let dense := (N.denseRange_embed X₁ Y₁).prodMap
    ((N.denseRange_embed X₂ Y₂).prodMap ((N.denseRange_embed Y₁ Z₁).prodMap (N.denseRange_embed Y₂ Z₂)))
  exact dense.induction_on (f, g, f', g') (p := fun p =>
      N.completedComp (N.completedTensor H p.1 p.2.1) (N.completedTensor H p.2.2.1 p.2.2.2) =
        N.completedTensor H (N.completedComp p.1 p.2.2.1) (N.completedComp p.2.1 p.2.2.2))
    (by unfold completedTensor; apply isClosed_eq <;> fun_prop)
    (by
      rintro ⟨a, b, c, e⟩
      change N.completedComp (N.completedTensor H (N.embed a) (N.embed b))
        (N.completedTensor H (N.embed c) (N.embed e)) =
        N.completedTensor H (N.completedComp (N.embed a) (N.embed c)) (N.completedComp (N.embed b) (N.embed e))
      simp only [completedTensor_embed, completedComp_embed, tensorHom_comp_tensorHom])

theorem completedTensor_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C}
    (f : Completion (N.AlgebraicHom X₁ Y₁)) (g : Completion (N.AlgebraicHom X₂ Y₂))
    (h : Completion (N.AlgebraicHom X₃ Y₃)) :
    N.completedComp (N.completedTensor H (N.completedTensor H f g) h) (N.embed (α_ Y₁ Y₂ Y₃).hom) =
      N.completedComp (N.embed (α_ X₁ X₂ X₃).hom) (N.completedTensor H f (N.completedTensor H g h)) := by
  let dense := (N.denseRange_embed X₁ Y₁).prodMap
    ((N.denseRange_embed X₂ Y₂).prodMap (N.denseRange_embed X₃ Y₃))
  exact dense.induction_on (f, g, h) (p := fun p =>
      N.completedComp (N.completedTensor H (N.completedTensor H p.1 p.2.1) p.2.2) (N.embed (α_ Y₁ Y₂ Y₃).hom) =
        N.completedComp (N.embed (α_ X₁ X₂ X₃).hom) (N.completedTensor H p.1 (N.completedTensor H p.2.1 p.2.2)))
    (by unfold completedTensor; apply isClosed_eq <;> fun_prop)
    (by
      rintro ⟨a, b, c⟩
      change N.completedComp (N.completedTensor H (N.completedTensor H (N.embed a) (N.embed b)) (N.embed c))
          (N.embed (α_ Y₁ Y₂ Y₃).hom) =
        N.completedComp (N.embed (α_ X₁ X₂ X₃).hom)
          (N.completedTensor H (N.embed a) (N.completedTensor H (N.embed b) (N.embed c)))
      simp only [completedTensor_embed, completedComp_embed, associator_naturality])

theorem completedLeft_unit (f : Completion (N.AlgebraicHom X Y)) :
    N.completedComp (N.completedLeft H (𝟙_ C) f) (N.embed (λ_ Y).hom) =
      N.completedComp (N.embed (λ_ X).hom) f :=
  (N.denseRange_embed X Y).induction_on f (by apply isClosed_eq <;> fun_prop)
    (fun f => by simp only [completedLeft_embed, completedComp_embed, leftUnitor_naturality])

theorem completedRight_unit (f : Completion (N.AlgebraicHom X Y)) :
    N.completedComp (N.completedRight H (𝟙_ C) f) (N.embed (ρ_ Y).hom) =
      N.completedComp (N.embed (ρ_ X).hom) f :=
  (N.denseRange_embed X Y).induction_on f (by apply isClosed_eq <;> fun_prop)
    (fun f => by simp only [completedRight_embed, completedComp_embed, rightUnitor_naturality])

/-- Tensoring descends to the category of completed Hom spaces. -/
@[instance_reducible]
def monoidalCompleted : MonoidalCategory N.Completed where
  tensorObj X Y := MonoidalCategoryStruct.tensorObj (C := C) X Y
  tensorHom f g := N.completedTensor H f g
  whiskerLeft X _ _ f := N.completedLeft H (show C from X) f
  whiskerRight f X := N.completedRight H (show C from X) f
  tensorUnit := 𝟙_ C
  associator X Y Z := N.toCompleted.mapIso (α_ (show C from X) (show C from Y) (show C from Z))
  leftUnitor X := N.toCompleted.mapIso (λ_ (show C from X))
  rightUnitor X := N.toCompleted.mapIso (ρ_ (show C from X))
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    let x : C := X
    let y : C := Y
    change N.completedTensor H (N.embed (𝟙 x)) (N.embed (𝟙 y)) = N.embed (𝟙 (x ⊗ y))
    rw [completedTensor_embed, id_tensorHom_id]
  tensorHom_comp_tensorHom f g h k := N.completedTensor_comp H f g h k
  whiskerLeft_id X Y := by
    let x : C := X
    let y : C := Y
    change N.completedLeft H x (N.embed (𝟙 y)) = N.embed (𝟙 (x ⊗ y))
    rw [completedLeft_embed, whiskerLeft_id]
  id_whiskerRight X Y := by
    let x : C := X
    let y : C := Y
    change N.completedRight H y (N.embed (𝟙 x)) = N.embed (𝟙 (x ⊗ y))
    rw [completedRight_embed, id_whiskerRight]
  associator_naturality f g h := N.completedTensor_assoc H f g h
  leftUnitor_naturality f := N.completedLeft_unit H f
  rightUnitor_naturality f := N.completedRight_unit H f
  pentagon W X Y Z := by
    let w : C := W
    let x : C := X
    let y : C := Y
    let z : C := Z
    change N.completedComp (N.completedRight H z (N.embed (α_ w x y).hom))
      (N.completedComp (N.embed (α_ w (x ⊗ y) z).hom) (N.completedLeft H w (N.embed (α_ x y z).hom))) =
        N.completedComp (N.embed (α_ (w ⊗ x) y z).hom) (N.embed (α_ w x (y ⊗ z)).hom)
    simp only [completedRight_embed, completedLeft_embed, completedComp_embed, pentagon]
  triangle X Y := by
    let x : C := X
    let y : C := Y
    change N.completedComp (N.embed (α_ x (𝟙_ C) y).hom) (N.completedLeft H x (N.embed (λ_ y).hom)) =
      N.completedRight H y (N.embed (ρ_ x).hom)
    simp only [completedRight_embed, completedLeft_embed, completedComp_embed, triangle]

/-- Left whiskering on the completion does not increase norms. -/
theorem norm_completedLeft_le (W : C) (f : Completion (N.AlgebraicHom X Y)) :
    ‖N.completedLeft H W f‖ ≤ ‖f‖ :=
  (N.denseRange_embed X Y).induction_on f (by apply isClosed_le <;> fun_prop)
    (fun f => by simpa only [completedLeft_embed, norm_embed] using H.left W f)

/-- Right whiskering on the completion does not increase norms. -/
theorem norm_completedRight_le (W : C) (f : Completion (N.AlgebraicHom X Y)) :
    ‖N.completedRight H W f‖ ≤ ‖f‖ :=
  (N.denseRange_embed X Y).induction_on f (by apply isClosed_le <;> fun_prop)
    (fun f => by simpa only [completedRight_embed, norm_embed] using H.right W f)

section Inclusion

/-- The inclusion into the completion is strong monoidal. -/
@[instance_reducible]
def monoidalToCompleted :
    letI := N.monoidalCompleted H
    N.toCompleted.Monoidal :=
  letI := N.monoidalCompleted H
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {_ _} f W => by
        erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact N.completedRight_embed H W f
      μIso_hom_natural_right := fun {_ _} W f => by
        erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact N.completedLeft_embed H W f
      associativity := fun X Y Z => by
        change N.completedComp (N.completedRight H Z (N.embed (𝟙 (X ⊗ Y))))
          (N.completedComp (N.embed (𝟙 ((X ⊗ Y) ⊗ Z))) (N.embed (α_ X Y Z).hom)) =
          N.completedComp (N.embed (α_ X Y Z).hom)
            (N.completedComp (N.completedLeft H X (N.embed (𝟙 (Y ⊗ Z)))) (N.embed (𝟙 (X ⊗ (Y ⊗ Z)))))
        simp only [completedRight_embed, completedLeft_embed, completedComp_embed, id_whiskerRight,
          whiskerLeft_id, Category.id_comp, Category.comp_id]
      left_unitality := fun X => by
        change N.embed (λ_ X).hom =
          N.completedComp (N.completedRight H X (N.embed (𝟙 (𝟙_ C))))
            (N.completedComp (N.embed (𝟙 ((𝟙_ C) ⊗ X))) (N.embed (λ_ X).hom))
        simp only [completedRight_embed, completedComp_embed, id_whiskerRight, Category.id_comp]
      right_unitality := fun X => by
        change N.embed (ρ_ X).hom =
          N.completedComp (N.completedLeft H X (N.embed (𝟙 (𝟙_ C))))
            (N.completedComp (N.embed (𝟙 (X ⊗ (𝟙_ C)))) (N.embed (ρ_ X).hom))
        simp only [completedLeft_embed, completedComp_embed, whiskerLeft_id, Category.id_comp] }

end Inclusion

section Dagger

variable (D : MonoidalDagger C) (N' : CStarNorm D.toComplexDagger) (H' : N'.TensorContractive)

theorem completedAdjoint_left (W : C) (f : Completion (N'.AlgebraicHom X Y)) :
    N'.completedAdjoint (N'.completedLeft H' W f) = N'.completedLeft H' W (N'.completedAdjoint f) :=
  (N'.denseRange_embed X Y).induction_on f (by apply isClosed_eq <;> fun_prop)
    (fun f => by simp only [completedAdjoint_embed, completedLeft_embed, D.adjoint_whiskerLeft])

theorem completedAdjoint_right (W : C) (f : Completion (N'.AlgebraicHom X Y)) :
    N'.completedAdjoint (N'.completedRight H' W f) = N'.completedRight H' W (N'.completedAdjoint f) :=
  (N'.denseRange_embed X Y).induction_on f (by apply isClosed_eq <;> fun_prop)
    (fun f => by simp only [completedAdjoint_embed, completedRight_embed, D.adjoint_whiskerRight])

/-- The dagger on the completion preserves the extended tensor. -/
def monoidalDaggerCompleted :
    letI := N'.monoidalCompleted H'
    MonoidalDagger N'.Completed :=
  letI := N'.monoidalCompleted H'
  { toComplexDagger := N'.dagger
    adjoint_whiskerLeft := fun W {_ _} f => completedAdjoint_left D N' H' (show C from W) f
    adjoint_whiskerRight := fun {_ _} f W => completedAdjoint_right D N' H' (show C from W) f
    adjoint_associator := fun X Y Z => by
      let x : C := X
      let y : C := Y
      let z : C := Z
      change N'.completedAdjoint (N'.embed (α_ x y z).hom) = N'.embed (α_ x y z).inv
      rw [completedAdjoint_embed, D.adjoint_associator]
    adjoint_leftUnitor := fun X => by
      let x : C := X
      change N'.completedAdjoint (N'.embed (λ_ x).hom) = N'.embed (λ_ x).inv
      rw [completedAdjoint_embed, D.adjoint_leftUnitor]
    adjoint_rightUnitor := fun X => by
      let x : C := X
      change N'.completedAdjoint (N'.embed (ρ_ x).hom) = N'.embed (ρ_ x).inv
      rw [completedAdjoint_embed, D.adjoint_rightUnitor] }

end Dagger

section Linear

variable [T : N.TensorContractive]

noncomputable local instance : MonoidalCategory N.Completed := N.monoidalCompleted T

/-- The completed category is monoidal preadditive. -/
theorem monoidal_completed_preadditive : MonoidalPreadditive N.Completed where
  whiskerLeft_zero := fun {X Y Z} =>
    map_zero (N.completedLeft T (X := (show C from Y)) (Y := (show C from Z)) X)
  zero_whiskerRight := fun {X Y Z} =>
    map_zero (N.completedRight T (X := (show C from Y)) (Y := (show C from Z)) X)
  whiskerLeft_add := fun {X Y Z} f g =>
    map_add (N.completedLeft T (X := (show C from Y)) (Y := (show C from Z)) X) f g
  add_whiskerRight := fun {X Y Z} f g =>
    map_add (N.completedRight T (X := (show C from Y)) (Y := (show C from Z)) X) f g

local instance : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive

/-- The completed category is monoidal linear. -/
theorem monoidal_completed_linear : MonoidalLinear ℂ N.Completed where
  whiskerLeft_smul := fun X {Y Z} r f =>
    map_smul (N.completedLeft T (X := (show C from Y)) (Y := (show C from Z)) X) r f
  smul_whiskerRight := fun r {Y Z} f X =>
    map_smul (N.completedRight T (X := (show C from Y)) (Y := (show C from Z)) X) r f

/-- Left whiskering on the completed category is continuous. -/
theorem continuous_completed_whiskerLeft (W : N.Completed) {X Y : N.Completed} :
    Continuous (fun f : X ⟶ Y => W ◁ f) :=
  (N.completedLeft T (X := (show C from X)) (Y := (show C from Y)) (show C from W)).continuous

/-- Right whiskering on the completed category is continuous. -/
theorem continuous_completed_whiskerRight (W : N.Completed) {X Y : N.Completed} :
    Continuous (fun f : X ⟶ Y => f ▷ W) :=
  (N.completedRight T (X := (show C from X)) (Y := (show C from Y)) (show C from W)).continuous

end Linear

end CStarNorm

/-- Algebraic tensoring by an object is contractive in the maximal norm. -/
theorem maximalCStarNorm_tensorContractive [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (D : MonoidalDagger C)
    (bounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, D.toComplexDagger.SquareBound f r)
    (rows : ∀ X : C, RowState D.toComplexDagger X) :
    (maximalCStarNorm D.toComplexDagger bounds rows).TensorContractive where
  left := fun W {_ _} f =>
    maximalNorm_functor_map_le D.toComplexDagger bounds D.toComplexDagger (tensorLeft W)
      (fun _ => (D.adjoint_whiskerLeft W _).symm) f
  right := fun W {_ _} f =>
    maximalNorm_functor_map_le D.toComplexDagger bounds D.toComplexDagger (tensorRight W)
      (fun _ => (D.adjoint_whiskerRight _ W).symm) f

end SymPlGH.ComplexDagger
