module

public import SymPlGH.Evaluation.Symmetric.CodePaletteInputs
public import SymPlGH.Evaluation.Symmetric.FullGrades
public import SymPlGH.Tensor.Symmetry.ProjectionSplitting

/-!
# The palette of a unit component

See Section 17. The palette of a unit component is its projection
completion `UnitPalette χ = DaggerKaroubi` of the component dagger: the objects are self-adjoint
idempotents. It is monoidal, braided and linear by restriction, carries the inherited monoidal
dagger (`paletteDagger`), and, for faithful positive rows and finite-dimensional Hom spaces of
the component, it is right rigid by the image projections of the mates (`paletteRightRigid`),
left rigid by the braiding, and idempotent complete (`palette_isIdempotentComplete`).

The grade projectors of the component are central idempotents, hence self-adjoint
(`grade_adjoint`), so they restrict to the palette (`paletteGrades`) with the double crossing as
the sum of phases (`palette_monodromy`), every grade is carried by the projection `V_g` of the
strand (`palette_exists_homogeneous`), and every balanced twist of the component gives a balanced
structural grading of the palette (`paletteBalanced`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid

variable {χ : K.ComponentDatum}

attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid

variable (χ) in
/-- **The palette of a unit component**: its projection completion. -/
abbrev UnitPalette : Type := DaggerKaroubi (K.componentDagger χ).toComplexDagger

/-- The projections are closed under tensor products. -/
theorem paletteProjectionMonoidal :
    (projectionProperty (K.componentDagger χ).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (K.componentDagger χ)

attribute [local instance] paletteProjectionMonoidal

/-- The monoidal dagger of the palette. -/
abbrev paletteDagger : MonoidalDagger (UnitPalette χ) :=
  DaggerKaroubi.monoidalDagger (K.componentDagger χ)

variable (rows : ∀ X : K.Component χ, (K.componentDagger χ).toComplexDagger.RowState X)
  (fin : ∀ X Y : K.Component χ, FiniteDimensional ℂ (X ⟶ Y))

/-- The right duals of the palette: the image projections of the mates. -/
@[instance_reducible]
def paletteRightRigid : RightRigidCategory (UnitPalette χ) :=
  Pair.daggerKaroubiRigid (K.componentDagger χ) rows fin

/-- The left duals of the palette, by the braiding. -/
@[instance_reducible]
def paletteLeftRigid : LeftRigidCategory (UnitPalette χ) :=
  letI := paletteRightRigid rows fin
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

include rows fin in
/-- **The palette is idempotent complete.** -/
theorem palette_isIdempotentComplete : IsIdempotentComplete (UnitPalette χ) :=
  Tensor.Symmetry.daggerKaroubi_isIdempotentComplete (K.componentDagger χ) rows (fun X => fin X X)

variable (G : K.OpenedGrades χ)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

namespace OpenedGrades

include rows in
/-- **The grade projectors are self-adjoint**: they are central idempotents. -/
theorem grade_adjoint (g : G.Γ) (X : K.Component χ) :
    (K.componentDagger χ).adjoint ((G.grades.projection g).app X) = (G.grades.projection g).app X :=
  Tensor.Symmetry.adjoint_eq_of_central_idempotent (rows X) _ (G.grades.idempotent X g)
    (fun h => ((G.grades.projection g).naturality h).symm)

/-- The grade projectors of the palette. -/
def paletteGrades : GradeProjectors (UnitPalette χ) G.Γ :=
  G.grades.karoubi.full (projectionProperty (K.componentDagger χ).toComplexDagger)

/-- **The double crossing is the sum of the phases** on the palette. -/
theorem palette_monodromy (X Y : UnitPalette χ) :
    (β_ X Y).hom ≫ (β_ Y X).hom = ∑ a, ∑ b, G.z a b •
      ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y) :=
  full_monodromySum _ G.grades.karoubi G.z (karoubi_monodromy_sum G.grades G.z G.monodromy_formula) X Y

/-- The grade block `V_g` of the strand as an object of the palette. -/
def paletteGradeBlock (g : G.Γ) : UnitPalette χ :=
  ⟨G.gradeBlock g, G.grade_adjoint rows g _⟩

include rows in
/-- **Every grade is carried by a nonzero object of the palette.** -/
theorem palette_exists_homogeneous (g : G.Γ) :
    ∃ X : UnitPalette χ, G.paletteGrades.Homogeneous X g ∧ 𝟙 X ≠ 0 := by
  refine ⟨G.paletteGradeBlock rows g, ?_, ?_⟩
  · apply (G.grades.karoubi.full_homogeneous_iff _).mpr
    apply Karoubi.hom_ext
    change G.P g ≫ G.P g = G.P g
    exact G.grades.idempotent _ g
  · intro h
    apply G.P_ne_zero g
    exact congrArg (fun f => (DaggerKaroubi.underlying (K.componentDagger χ).toComplexDagger f)) h

variable (t : 𝟭 (K.Component χ) ⟶ 𝟭 (K.Component χ)) (unit : t.app (𝟙_ (K.Component χ)) = 𝟙 _)
  (tensor : ∀ X Y : K.Component χ,
    t.app (X ⊗ Y) = ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (t.app X ⊗ₘ t.app Y))

/-- The twist of the palette restricted from a twist of the component. -/
def paletteTwist : 𝟭 (UnitPalette χ) ⟶ 𝟭 (UnitPalette χ) :=
  fullNaturalEnd _ (karoubiNaturalEnd t)

/-- **A balanced twist of the component gives a balanced grading of the palette.** -/
def paletteBalanced :
    letI := paletteLeftRigid rows fin
    haveI := palette_isIdempotentComplete rows fin
    G.paletteGrades.toStructuralGrading.Balanced :=
  letI := paletteLeftRigid rows fin
  haveI := palette_isIdempotentComplete rows fin
  G.paletteGrades.balancedOfMonodromySum (paletteTwist t)
    (full_twist_unit _ _ (karoubiNaturalEnd_app_eq_id t _ unit))
    (full_twist_tensor _ _ (karoubiTwist_balanced t tensor)) G.z G.z_one_left G.palette_monodromy

end OpenedGrades

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
