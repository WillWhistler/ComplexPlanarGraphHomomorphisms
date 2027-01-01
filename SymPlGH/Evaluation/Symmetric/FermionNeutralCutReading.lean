module

public import SymPlGH.Evaluation.Symmetric.SectorNeutralCut
public import SymPlGH.Evaluation.Symmetric.FermionNeutralSplit
public import SymPlGH.Literature.CompactOpeningOrthonormalSplit
public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame
public import SymPlGH.Evaluation.Ordinary.RangeNeutralFrame
public import SymPlGH.Evaluation.Symmetric.ReadingFibreMor
public import SymPlGH.Evaluation.Symmetric.FermionSuperPoints
public import SymPlGH.Evaluation.Symmetric.FermionNeutralCutLift
public import SymPlGH.Literature.CompactOpeningCompletedRowState
public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion
public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal
public import SymPlGH.Evaluation.Ordinary.Palette.StateOrbitCut
public import SymPlGH.Evaluation.Symmetric.OrbitCutRightShift

/-!
# The neutral frame of the fermionic fibre at the pointed cut category of a reading

See Lemma 17.16. With the monoidal structures
used by the readings at the pointed cut category of a selected orbit: let the fermion `cf` of the pointed cut category
be the image `Q(f_K)` of an object `f_K` of the completed projection palette along the orbit quotient and its
projections, with a square, no points and a scalar-simple unit, and let an object `N` be resolved by copies of the
unit and of `f_K`. For a reading at the cut and an isometry `ι : Q N → W` whose range is closed under the read product
and contains the read unit, the images of orthonormal even and odd points of `N` are an orthonormal neutral frame of
the part of the fermionic fibre over the pairs fixed by the fibre of the range projection `ι† ι`
(`exists_rangeNeutralFrame_at_readingCut`, and from a neutral sector of the palette
`exists_rangeNeutralFrame_of_paletteSector`). The functor `Q` is full (`readingOrbitCut_map_surjective`) and a dagger
tensor functor, so the product, the unit and the square are lifted along it (`exists_mul_lift`, `exists_unit_lift`,
`exists_square_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {P : Type} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
variable {E : Type} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center P} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.Braided]
  (K : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal

local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point

attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive openedOrbitCut_linear

local notation "M" => completedProjectionNorm N
local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

set_option quotPrecheck false in
local notation "Qf" => (q) ⋙ projectionIncl (Dq)

/-- **The scalar state of the selected dagger** at a scalar-simple object, from the positive squares. -/
def readingSelectionRowState
    (squares : ∀ {W X : (M).Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g)
    {A : (M).Completed} (h : ScalarSimple A) : S.dagger.toComplexDagger.RowState A :=
  S.dagger_eq ▸ SymPlGH.CompactOpening.CStarNorm.completedRowState (M) h (fun _ g => squares g)

set_option quotPrecheck false in
local notation "pOC" => paletteOrbitCut K passageUnitary N S

set_option quotPrecheck false in
local notation "preK" V => (M).toCompleted.obj ((projectionIncl (CStarNorm.monoidalDaggerCompleted
  (daggerMonoidalOpened K passageUnitary) N T)).obj (N.toCompleted.obj ((inclusion (centralImage J') F).obj V)))

attribute [local instance] SymPlGH.Evaluation.Ordinary.Palette.paletteOrbitCut_additive
  SymPlGH.Evaluation.Ordinary.Palette.paletteOrbitCut_linear

/-- **A reading of the palette whose nonzero read maps generate the unit, read at the pointed cut category.** -/
abbrev paletteCutReading {L : Type} {Fa : Alphabet L} (Rp : GeneratedReading paletteDagger Fa)
    (hR : Rp.UnitDetects) : GeneratedReading (OCd) Fa :=
  Rp.comp (pOC) (paletteOrbitCut_daggerTensor K passageUnitary N S).map_adjoint
    (paletteOrbitCut_daggerTensor K passageUnitary N S).μ_unitary
    (paletteOrbitCut_daggerTensor K passageUnitary N S).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h)

/-- The orbit cut of a completed object is its image under the orbit cut functor. -/
theorem orbitCompletedCut_eq_obj (X : (M).Completed) : orbitCompletedCut S X = (Qf).obj X := rfl

/-- The cut reading of the point multiplication. -/
theorem paletteCutReading_pointMul {L : Type} {Fa : Alphabet L} (Rp : GeneratedReading paletteDagger Fa)
    (hR : Rp.UnitDetects) {Nw : Word L} (μw : Fa.homSpan (.tensor Nw Nw) Nw) :
    (paletteCutReading K passageUnitary N S Rp hR).pointMul μw =
      μ (pOC) (Rp.w Nw) (Rp.w Nw) ≫ (pOC).map (Rp.pointMul μw) :=
  (Category.assoc (μ (pOC) (Rp.w Nw) (Rp.w Nw)) ((pOC).map (Rp.e Nw Nw).inv) ((pOC).map (Rp.G μw))).trans
    (congrArg (μ (pOC) (Rp.w Nw) (Rp.w Nw) ≫ ·) ((pOC).map_comp (Rp.e Nw Nw).inv (Rp.G μw)).symm)

end SymPlGH.Evaluation.Symmetric
