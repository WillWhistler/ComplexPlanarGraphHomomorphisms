module

public import SymPlGH.Evaluation.Symmetric.ComponentCurl
public import SymPlGH.Evaluation.Symmetric.CodePalette
public import SymPlGH.Tensor.Symmetry.CurlUnit
public import SymPlGH.Literature.CompactOpeningRightCurlMate
public import SymPlGH.Evaluation.Frames.SectorCurl

/-!
# The curl twist of the palette of a unit component

See Section 17. The unit cup of the native duals is an
isometry, so the curl of the unit range, which is its closed loop, is the identity
(`TypedFamily.range_curl_unit`), and so is the curl of the unit of a unit component
(`componentCurl_unit`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger OrderedCoordinateMatrix Word
open scoped Matrix Kronecker

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)

/-- The coevaluation matrix of the one-point label set is an isometry. -/
theorem coevM_unit_isometry :
    (coevM (Equiv.refl Unit))ᴴ * coevM (Equiv.refl Unit) = (1 : Matrix Unit Unit ℂ) := by
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, coevM]

include Φ in
/-- **The unit cup of the native duals is an isometry.** -/
theorem TypedFamily.obj_unit_cup_isometry :
    letI := Φ.rigidObj
    η_ (⟨.empty⟩ : Obj F₁) (⟨.empty⟩ : Obj F₁)ᘁ ≫
      (Obj.monoidalDagger F₁).adjoint (η_ (⟨.empty⟩ : Obj F₁) (⟨.empty⟩ : Obj F₁)ᘁ) = 𝟙 _ := by
  let _ := Φ.rigidObj
  apply Obj.read_injective
  rw [Obj.read_comp, Obj.read_id]
  have h1 : Obj.read ((Obj.monoidalDagger F₁).adjoint (η_ (⟨.empty⟩ : Obj F₁) (⟨.empty⟩ : Obj F₁)ᘁ)) =
      (Obj.read (η_ (⟨.empty⟩ : Obj F₁) (⟨.empty⟩ : Obj F₁)ᘁ))ᴴ := rfl
  have h2 : Obj.read (η_ (⟨.empty⟩ : Obj F₁) (⟨.empty⟩ : Obj F₁)ᘁ) = coevM (Φ.duals.equiv .empty) :=
    rfl
  rw [h1, h2]
  exact coevM_unit_isometry

/-- **The curl of the unit range is the identity.** -/
theorem TypedFamily.range_curl_unit :
    Evaluation.Symmetric.CodeOpeningData.rangeCurl (𝟙_ Φ.Ranges) = 𝟙 _ :=
  SymPlGH.Evaluation.Frames.rangeCurl_unit ..

end SymPlGH.Decision.Spaces

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid
attribute [local instance] paletteProjectionMonoidal

/-- **The curl of the unit of a unit component is the identity.** -/
theorem componentCurl_unit : componentCurl χ (𝟙_ (K.Component χ)) = 𝟙 _ := by
  have e := componentCurl_obj χ (𝟙_ Φ.Ranges)
  rw [Φ.range_curl_unit] at e
  exact e.trans ((congrArg (toComponent χ).map
    ((inclusion (centralImage K.J) K.fib).map_id _)).trans ((toComponent χ).map_id _))

variable (sectorCurl : K.SectorCurl)

include sectorCurl in
/-- **The mates of projections are projections** in a unit component: the curl is natural. -/
theorem palette_mate_projection (X : Karoubi (K.Component χ))
    (h : projectionProperty (K.componentDagger χ).toComplexDagger X) :
    projectionProperty (K.componentDagger χ).toComplexDagger (Xᘁ) :=
  starMate_of_rightCurl_natural (K.componentDagger χ) X.p h (componentCurl_natural χ sectorCurl X.p)

/-- The right duals of the palette by the mates of the projections. -/
@[instance_reducible]
def paletteMateRigid : RightRigidCategory (UnitPalette χ) :=
  fullRightRigid _ (palette_mate_projection χ sectorCurl)

variable (rows : ∀ X : K.Component χ, (K.componentDagger χ).toComplexDagger.RowState X)
  (fin : ∀ X Y : K.Component χ, FiniteDimensional ℂ (X ⟶ Y)) (G : K.OpenedGrades χ)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **The curl twist of the palette**: the balanced structural grading whose twist is the curl. -/
def OpenedGrades.paletteCurlBalanced :
    letI := paletteLeftRigid rows fin
    haveI := palette_isIdempotentComplete rows fin
    G.paletteGrades.toStructuralGrading.Balanced :=
  G.paletteBalanced rows fin (componentCurlTwist χ sectorCurl) (componentCurl_unit χ)
    (componentCurl_balanced χ)

/-- **The twist of the palette is the curl** of every object with its cup by the mates and the
adjoint cap. -/
theorem OpenedGrades.palette_canonical (X : UnitPalette χ) :
    letI := paletteLeftRigid rows fin
    haveI := palette_isIdempotentComplete rows fin
    letI := paletteMateRigid χ sectorCurl
    (G.paletteCurlBalanced χ sectorCurl rows fin).twist.app X =
      rightTensorCurl (η_ X Xᘁ) (paletteDagger.adjoint (η_ X Xᘁ)) (β_ X X).hom := by
  let _ := paletteMateRigid χ sectorCurl
  apply DaggerKaroubi.underlying_injective (K.componentDagger χ).toComplexDagger
  change X.obj.p ≫ componentCurl χ X.obj.X =
    (rightTensorCurl (η_ X Xᘁ) (paletteDagger.adjoint (η_ X Xᘁ)) (β_ X X).hom).hom.f
  rw [Tensor.Symmetry.projectionCurl_hom_f (K.componentDagger χ) (palette_mate_projection χ sectorCurl) X]

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
