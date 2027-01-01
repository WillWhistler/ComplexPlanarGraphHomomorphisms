module

public import SymPlGH.Evaluation.Ordinary.Palette.CutFermionCupWeights
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutLoopWeights
public import SymPlGH.Evaluation.Ordinary.Palette.CutRosterFermionCount

/-!
# The loop weights at the labels of a fermion of the cut from the unit-point support of the pins

See Lemmas 17.19, 17.16 and 17.27. Outside the plain case a scaled pin of the cut is supported at
the roster shifts of its source by the two
labels of its grade, which have one left unit point. One label `τ t` of each grade and its products with the fermion
label `fl` are all the labels, and `fl` fixes the unit points, so the left unit points of the shifts of a roster label
by the labels `τ t` cover the unit points equally often (`rosterLeftPoint_shift_fibre_card_fermion`). The weights of
the inner labels of the record COPY cup at the labels of a fermion of the cut therefore average through the left unit
points of the pairs (`recordZCutFermion_cupWeight_average_of_val`, from `stateCut_cupWeight_average_of_val` and
`cupWeight_average_reindex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary

universe u
section Cut

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (SymPlGH.Evaluation.Ordinary.TypedRecord.LineLetter L.period))

local notation "αA" => (Word.letter (some SymPlGH.Evaluation.Ordinary.TypedRecord.CompiledLetter.even :
  PLetter L.period))

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)

variable {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type} [Group Ab] (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

set_option quotPrecheck false in
local notation "SR" => stateCutReading P words Kf passageUnitary N Sel R hR
set_option quotPrecheck false in
local notation "dC" => orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point
set_option quotPrecheck false in
local notation "actC" => completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
variable (Z : ZChart P words)

set_option quotPrecheck false in
local notation "RZ" => (recordZReading Z (stateCutReading P words Kf passageUnitary N Sel R hR) :
  GeneratedReading (dC) (recordZPalette P words Z))

/-- **The weights of the inner labels of the record COPY cup at the labels of a fermion of the cut average through
the left unit points of the pairs** (Lemmas 17.19, 17.16 and 17.26): as `recordZCutFermion_cupWeight_average`,
for orthogonal self-adjoint images of the scaled pins summing to the identity, each killing the arrows into the roster
labels whose left unit point is not that of the roster shift by its label `τ t`, the labels `τ t` and `fl τ t` being
all the labels, each once. -/
theorem recordZCutFermion_cupWeight_average_of_val
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion Sel squares) (fl : Ab)
    (hσe : (orbitRosterPointed Sel squares).labelShift cf.square =
      (letI := Sel.finiteLabels; letI := (actC); rosterShift Sel fl))
    (hcent : OrbitUnitCentral Sel (Sel.labels.obj fl))
    (c z : ℂ)
    (hidem : ∀ g h, stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g ≫
      stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c h =
        if g = h then stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g else 0)
    (hadj : ∀ g, (dC).adjoint (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g) =
      stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g)
    (htot : ∑ g, stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g = 𝟙 _)
    {shift : Fin D → OrbitRoster Sel → OrbitRoster Sel} (τ : Fin D → Ab)
    (hτ : Function.Bijective fun ts : Fin D × Bool => cond ts.2 (fl * τ ts.1) (τ ts.1))
    (hshift : ∀ t a, shift t a = (letI := Sel.finiteLabels; letI := (actC); rosterShift Sel (τ t) a))
    (hsupp : haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      ∀ x t (b : OrbitRoster Sel), rosterLeftPoint Sel b ≠ rosterLeftPoint Sel (shift t x) →
        ∀ w : (orbitRosterPointed Sel squares).obj x ⟶ (SR).w αA ⊗ (orbitRosterPointed Sel squares).obj b,
          w ≫ (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c t ▷
            (orbitRosterPointed Sel squares).obj b) = 0)
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (stateCupA P words)) ≫
      ((R.e αA αA).hom ≫ ((c • statePinA P words R O t) ▷ R.w αA) ≫ (R.e αA αA).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (stateCupA P words)) = z • 𝟙 _)
    (x₀ : cf.Pairs) (g : OrbitPoint Sel → ℂ) :
    haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    ∑ b : cf.Pairs × Bool, cupWeight (d := dC) cf.labels (RZ) (recordZCupA Z) (x₀, false) b *
        g (cutFermionLeftPoint Sel squares cf b.1) =
      ((Fintype.card (Fin D) : ℂ) * z) * ((Fintype.card (cf.Pairs × Bool) : ℂ)⁻¹ *
        ∑ b : cf.Pairs × Bool, g (cutFermionLeftPoint Sel squares cf b.1)) := by
  have := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  classical
  exact cupWeight_average_reindex (orbitRosterPointed Sel squares)
    ((orbitRosterPointed Sel squares).fermionSplit cf.square cf.free) (RZ) (recordZCupA Z) (rosterLeftPoint Sel)
    (fun b => cutFermionLeftPoint Sel squares cf b.1) (rosterLeftPoint_fermionSplit Sel squares cf fl hσe hcent)
    (x₀, false)
    (fun f => stateCut_cupWeight_average_of_val P words Ssym Kf passageUnitary N Sel R hR O squares c z hidem hadj htot
      ((orbitRosterPointed Sel squares).fermionSplit cf.square cf.free (x₀, false)) _
      (fun p => rosterLeftPoint_shift_fibre_card_fermion Sel τ fl hcent hτ
        ((orbitRosterPointed Sel squares).fermionSplit cf.square cf.free (x₀, false))
        (fun t => shift t ((orbitRosterPointed Sel squares).fermionSplit cf.square cf.free (x₀, false)))
        (fun t => hshift t _) p) (hsupp _) hpal (RZ) (recordZCupA Z) (recordZStrandIncl Z (SR))
      (recordZStrandIncl Z (SR)) (recordZ_cupIdentified Z (SR)) f) g

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
