module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutFiniteHoms
public import SymPlGH.Evaluation.Ordinary.Palette.ReindexCups
public import SymPlGH.Evaluation.Ordinary.Palette.CutFermionLeftPoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZLoop
public import SymPlGH.Evaluation.Symmetric.OrbitRosterDuals

/-!
# The roster facts at the labels of a fermion of the cut

See Lemmas 17.16, 17.19 and 17.27. The labels over the pairs of a fermion of the cut are the roster
cuts reindexed along the
split `(a, s) ↦ b_a ⊗ f^s` (`CutFermion.labels`). So every roster cut has a dual (`cutFermion_hasDual`), a cup on two
letters standard over the roster is standard over the labels of the fermion (`cutFermion_cupStandard`, from
`cupStandard_reindex`), and when the fermion moves the roster cuts as the roster shift by a label on which the unit
actions agree, the left unit point of the label `(a, s)` is that of the pair `a` (`rosterLeftPoint_fermionSplit`), so
the weights of the inner labels of the record COPY cup at the base label `(x₀, 0)` average over the labels of the
fermion through the left unit points of the pairs (`recordZCutFermion_cupWeight_average`, from
`recordZCut_cupWeight_average_of` and `cupWeight_average_reindex`).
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

section Generic

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
  (cf : CutFermion S squares)

/-- **The left unit point of a label of a fermion of the cut is that of its pair** (Lemma 17.16: the fermion moves
every label but no unit point) when the fermion moves the roster cuts as the roster shift by a label `fl` on which the
unit actions agree. -/
theorem rosterLeftPoint_fermionSplit (fl : Ab)
    (hσe : (orbitRosterPointed S squares).labelShift cf.square =
      (letI := S.finiteLabels; letI := (act); rosterShift S fl))
    (hcent : OrbitUnitCentral S (S.labels.obj fl)) (b : cf.Pairs × Bool) :
    rosterLeftPoint S ((orbitRosterPointed S squares).fermionSplit cf.square cf.free b) =
      cutFermionLeftPoint S squares cf b.1 := by
  let := S.finiteLabels
  let := (act)
  let e := (orbitRosterPointed S squares).fermionSplit cf.square cf.free
  obtain ⟨a, s⟩ := b
  cases s
  · rfl
  · have h1 : e (a, true) = rosterShift S fl (e (a, false)) := by
      have h := (orbitRosterPointed S squares).labelShift_fermionSplit cf.square cf.free (a, false)
      rw [hσe] at h
      exact h.symm
    change rosterLeftPoint S (e (a, true)) = rosterLeftPoint S (e (a, false))
    rw [h1]
    exact rosterLeftPoint_shift_of_central S fl hcent (e (a, false))

end Generic

/-! ## The weights of the record COPY cup at the labels of a fermion of the cut -/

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

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
