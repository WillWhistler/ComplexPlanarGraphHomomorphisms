module

public import SymPlGH.Evaluation.Symmetric.PaletteCurlSquare
public import SymPlGH.Tensor.Symmetry.ExchangedPair

/-!
# The exchanged cups of the even palette

See Section 17. Take the left duals of the palette by
the braiding from its duals by mates (`paletteMateLeftRigid`): the left dual of an object is then
its right dual, so the right dual of an even object is even. With these duals the curl twist is a
balanced structural grading (`OpenedGrades.paletteMateBalanced`) whose twist is the curl on every
object and squares to the identity on grade one. The cup of every even object and the adjoint
of its evaluation are a conjugate pair of the even part whose cups are exchanged by the symmetry
(`OpenedGrades.palette_exchanged`).
-/

@[expose] public section

noncomputable section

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

variable (sectorCurl : K.SectorCurl)
  (rows : ∀ X : K.Component χ, (K.componentDagger χ).toComplexDagger.RowState X)
  (fin : ∀ X Y : K.Component χ, FiniteDimensional ℂ (X ⟶ Y)) (G : K.OpenedGrades χ)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- The left duals of the palette, by the braiding from the duals by mates. -/
@[instance_reducible]
def paletteMateLeftRigid : LeftRigidCategory (UnitPalette χ) :=
  letI := paletteMateRigid χ sectorCurl
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

/-- **The curl twist of the palette with the duals by mates.** -/
def OpenedGrades.paletteMateBalanced :
    letI := paletteMateLeftRigid χ sectorCurl
    haveI := palette_isIdempotentComplete rows fin
    G.paletteGrades.toStructuralGrading.Balanced :=
  letI := paletteMateLeftRigid χ sectorCurl
  haveI := palette_isIdempotentComplete rows fin
  G.paletteGrades.balancedOfMonodromySum (paletteTwist (componentCurlTwist χ sectorCurl))
    (full_twist_unit _ _ (karoubiNaturalEnd_app_eq_id _ _ (componentCurl_unit χ)))
    (full_twist_tensor _ _ (karoubiTwist_balanced _ (componentCurl_balanced χ))) G.z G.z_one_left
    G.palette_monodromy

/-- **The twist of the palette is the curl** with the duals by mates. -/
theorem OpenedGrades.paletteMate_canonical (X : UnitPalette χ) :
    letI := paletteMateLeftRigid χ sectorCurl
    haveI := palette_isIdempotentComplete rows fin
    letI := paletteMateRigid χ sectorCurl
    (G.paletteMateBalanced χ sectorCurl rows fin).twist.app X =
      rightTensorCurl (η_ X Xᘁ) (paletteDagger.adjoint (η_ X Xᘁ)) (β_ X X).hom :=
  G.palette_canonical χ sectorCurl rows fin X

variable (letter : Φ.LetterCurlUnitary)

include letter in
/-- **The curl twist squares to the identity on grade one** with the duals by mates. -/
theorem OpenedGrades.paletteMate_sq (X : UnitPalette χ) :
    letI := paletteMateLeftRigid χ sectorCurl
    haveI := palette_isIdempotentComplete rows fin
    G.paletteGrades.Homogeneous X 1 →
      (G.paletteMateBalanced χ sectorCurl rows fin).twist.app X ≫
        (G.paletteMateBalanced χ sectorCurl rows fin).twist.app X = 𝟙 X :=
  G.paletteCurl_sq χ letter sectorCurl rows fin X

/-- **The cups of an even palette object are exchanged by the symmetry.** -/
theorem OpenedGrades.palette_exchanged :
    letI := paletteMateLeftRigid χ sectorCurl
    haveI := palette_isIdempotentComplete rows fin
    letI := paletteMateRigid χ sectorCurl
    ∀ V0 : G.paletteGrades.Even (G.paletteMateBalanced χ sectorCurl rows fin),
      ∃ P : Tensor.Symmetry.ConjugatePair (G.paletteGrades.evenDagger (G.paletteMateBalanced χ sectorCurl rows fin)
        paletteDagger) V0, P.r ≫ (β_ P.dual V0).hom = P.s := by
  let _ := paletteMateLeftRigid χ sectorCurl
  have _ := palette_isIdempotentComplete rows fin
  let _ := paletteMateRigid χ sectorCurl
  intro V0
  exact Tensor.Symmetry.exists_exchanged_of_curl G.paletteGrades
    (G.paletteMateBalanced χ sectorCurl rows fin) paletteDagger (palette_braiding_unitary χ)
    (fun X _ => G.paletteMate_canonical χ sectorCurl rows fin X) V0
    (G.paletteGrades.leftDual_even (G.paletteMateBalanced χ sectorCurl rows fin) V0.property)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
