module

public import SymPlGH.Evaluation.Symmetric.OrbitCutImageCentral
public import SymPlGH.Evaluation.Symmetric.CentreConjugationProducts
public import SymPlGH.Core.CentralPassageWords

/-!
# Central comparisons of the functor to the pointed cut category

See Lemma 17.16: `N^+ = 1^(+m)` and `N^- = f^(+m')` in
`Z(C_2)`. The tensor of two transparent half-braidings of palette objects, and the half-braiding
of the unit, are transparent (`tensorHB_transparent`, `unitHB_transparent`). For a monoidal functor and half-braidings
of images that are the images of half-braidings at an object `U`, the comparison `μ` commutes at the image of `U`
with the tensor of the image half-braidings and the image half-braiding of the tensor (`imageBraiding_tensor_comm`),
and `ε` with the half-braiding of the unit and the image half-braiding of the unit (`imageBraiding_unit_comm`). Every
object of the pointed cut category is a retract of the image of a palette object (`paletteOrbitCut_retract`): each
projection completion step exhibits an object as a retract of the trivial corner of its carrier
(`projectionInclRetract`). So the comparisons of the functor to the pointed cut category are central for the carried
half-braidings (`paletteOrbitCut_μ_central`, `paletteOrbitCut_ε_central`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v uS vS w u₁ v₁ u₂ v₂

section Transparent

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P]
variable {E : Type uS} [Category.{vS} E] [MonoidalCategory E] (J' : E ⥤ Center P)

/-- **The tensor of two transparent half-braidings is transparent.** -/
theorem tensorHB_transparent {Z Z' : P} {b : HalfBraiding Z} {b' : HalfBraiding Z'}
    (t : ∀ A, (centralPassage J' A Z).inv = (b.β ((centralImage J').obj A)).hom)
    (t' : ∀ A, (centralPassage J' A Z').inv = (b'.β ((centralImage J').obj A)).hom) (A : E) :
    (centralPassage J' A (Z ⊗ Z')).inv = ((tensorHB b b').β ((centralImage J').obj A)).hom := by
  have hm : (centralPassage J' A (Z ⊗ Z')).hom = (α_ _ _ _).inv ≫ ((centralPassage J' A Z).hom ▷ Z') ≫
      (α_ _ _ _).hom ≫ (Z ◁ (centralPassage J' A Z').hom) ≫ (α_ _ _ _).inv := (J'.obj A).2.monoidal Z Z'
  apply Iso.inv_ext
  rw [hm]
  simp only [tensorHB, Center.tensorObj, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    ← t A, ← t' A]
  simp

/-- **The half-braiding of the unit is transparent.** -/
theorem unitHB_transparent (A : E) :
    (centralPassage J' A (𝟙_ P)).inv = ((unitHB (Q := P)).β ((centralImage J').obj A)).hom := by
  have hu : (centralPassage J' A (𝟙_ P)).hom = (ρ_ _).hom ≫ (λ_ _).inv := SymPlGH.halfBraiding_unit_hom (J'.obj A).2
  apply Iso.inv_ext
  rw [hu, unitHB_β_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

end Transparent

section Image

variable {Q : Type u₁} {cQ : Category.{v₁} Q} {mQ : MonoidalCategory Q}
variable {Q' : Type u₂} {cQ' : Category.{v₂} Q'} {mQ' : MonoidalCategory Q'}
variable (Φ : Q ⥤ Q') {hΦ : Φ.Monoidal}

/-- **The tensor comparison commutes with image half-braidings** at the image of an object at which the
half-braidings of the two factors and of their tensor are images. -/
theorem imageBraiding_tensor_comm {X Y : Q} (b : HalfBraiding X) (b' : HalfBraiding Y)
    {hX : HalfBraiding (Φ.obj X)} {hY : HalfBraiding (Φ.obj Y)} {hT : HalfBraiding (Φ.obj (X ⊗ Y))} (U : Q)
    (h₁ : ImageBraidingAt Φ b hX U) (h₂ : ImageBraidingAt Φ b' hY U)
    (h₃ : ImageBraidingAt Φ (Center.tensorObj ⟨X, b⟩ ⟨Y, b'⟩).2 hT U) :
    (Functor.LaxMonoidal.μ Φ X Y ▷ Φ.obj U) ≫ (hT.β (Φ.obj U)).hom =
      ((Center.tensorObj ⟨_, hX⟩ ⟨_, hY⟩).2.β (Φ.obj U)).hom ≫ (Φ.obj U ◁ Functor.LaxMonoidal.μ Φ X Y) := by
  unfold ImageBraidingAt at h₁ h₂ h₃
  rw [h₃]
  simp only [Center.tensorObj, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [h₁, h₂]
  simp only [Functor.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- **The unit comparison commutes with image half-braidings** at the image of an object at which the half-braiding
of the image of the unit is the image of a half-braiding of the unit by the unitors. -/
theorem imageBraiding_unit_comm {u : HalfBraiding (𝟙_ Q)} (hu : ∀ V, (u.β V).hom = (λ_ V).hom ≫ (ρ_ V).inv)
    {u' : HalfBraiding (𝟙_ Q')} (hu' : ∀ V, (u'.β V).hom = (λ_ V).hom ≫ (ρ_ V).inv)
    {hU : HalfBraiding (Φ.obj (𝟙_ Q))} (U : Q) (h : ImageBraidingAt Φ u hU U) :
    (Functor.LaxMonoidal.ε Φ ▷ Φ.obj U) ≫ (hU.β (Φ.obj U)).hom =
      (u'.β (Φ.obj U)).hom ≫ (Φ.obj U ◁ Functor.LaxMonoidal.ε Φ) := by
  unfold ImageBraidingAt at h
  rw [h, hu, hu']
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_ε_η_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

end Image

section Retract

variable {C : Type u} {cC : Category.{v} C} {mC : MonoidalCategory C}

/-- **The commutation of an arrow with two half-braidings passes to retracts.** -/
theorem halfBraiding_comm_of_retract {X Y : C} {b : HalfBraiding X} {b' : HalfBraiding Y} {g : X ⟶ Y} {U V : C}
    (r : Retract U V) (h : (g ▷ V) ≫ (b'.β V).hom = (b.β V).hom ≫ (V ◁ g)) :
    (g ▷ U) ≫ (b'.β U).hom = (b.β U).hom ≫ (U ◁ g) :=
  SymPlGH.passageEquation_retract (X := ⟨X, b⟩) (Y := ⟨Y, b'⟩) r h

end Retract

section Projection

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)

/-- **A projection corner is a retract of the trivial corner of its carrier.** -/
def projectionInclRetract (U : DaggerKaroubi D.toComplexDagger) : Retract U ((projectionIncl D).obj U.obj.X) where
  i := ObjectProperty.homMk (Karoubi.decompId_i U.obj)
  r := ObjectProperty.homMk (Karoubi.decompId_p U.obj)
  retract := ObjectProperty.hom_ext _ (Karoubi.decompId U.obj).symm

end Projection

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
variable {E : Type uS} [Category.{vS} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center P} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (K : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

local notation "DO" => daggerMonoidalOpened K passageUnitary

attribute [local instance] orbitImageOpenedMonoidal orbitImageOpenedPreadditive orbitImageOpenedLinear
  orbitImageInclusion
variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N T

local notation "M" => completedProjectionNorm N

attribute [local instance] orbitImageCompletedMonoidal orbitImageCompletedPreadditive orbitImageCompletedLinear
  orbitImageToCompleted orbitImageNKaroubiLinear orbitImageNKaroubiMonoidal orbitImageNKaroubiPreadditive
  orbitImageNKaroubiMonoidalLinear orbitImageProjectionMonoidal orbitImageProjectionIncl
  orbitImageDCProjectionMonoidal orbitImageProjectionContractive orbitImageProjectionCompleted
  orbitImageProjectionCompletedPreadditive orbitImageProjectionCompletedLinear orbitImageProjectionToCompleted
variable {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))

local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] orbitImageResolves orbitImageCongruence orbitImageQuotientMonoidal
  orbitImageQuotientProjection orbitImageQuotientPreadditive orbitImageQuotientLinear orbitImageKaroubiMonoidal
  orbitImageKaroubiLinear orbitImageKaroubiPreadditive orbitImageKaroubiMonoidalLinear orbitImageCutProjectionMonoidal
  orbitImageCutIncl orbitImageStable

attribute [local instance] paletteOrbitCutMonoidal

/-- **Every object of the pointed cut category is a retract of the image of a palette object**: of the trivial
corner of its carrier in the orbit quotient, whose carrier in the projections of the completed opening is in turn a
retract of the trivial corner of an object of the opening. -/
def paletteOrbitCutRetract (U : OC) :
    Retract U ((paletteOrbitCut K passageUnitary N S).obj
      (show DaggerKaroubi (DC).toComplexDagger from U.obj.X.as).obj.X) :=
  (projectionInclRetract (Dq) U).trans ((projectionInclRetract (DC) U.obj.X.as).map
    ((M).toCompleted ⋙ (q) ⋙ projectionIncl (Dq)))

variable {Z : P} (b : HalfBraiding Z) (t : ∀ A, (centralPassage J' A Z).inv = (b.β ((centralImage J').obj A)).hom)
variable {Z' : P} (b' : HalfBraiding Z') (t' : ∀ A, (centralPassage J' A Z').inv = (b'.β ((centralImage J').obj A)).hom)

end SymPlGH.Evaluation.Symmetric
