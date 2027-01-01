module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePlainPalette
public import SymPlGH.Evaluation.Symmetric.OpenedPointsMap
public import SymPlGH.Evaluation.Symmetric.OrbitCutFibre
public import SymPlGH.Evaluation.Symmetric.ReadingOrbitCut

/-!
# The plain palette of the regular fibre at the pointed cut category of a selected orbit

Lemmas 17.15 and 17.16 (the fibre without a fermion; the central functor from the zero-grade part).
Let a palette with a monoidal dagger be opened along a central
functor with a dagger fibre and unitary passages, completed in a tensor-contractive C⋆ norm, and let `S`
be a selected orbit of the completion of its projections. The functor to the pointed cut category of `S`
(`paletteOrbitCut`) is a dagger tensor functor that kills no arrow generating the unit, so a reading of
the palette with field lines on states whose nonzero read maps generate the unit is read in the pointed
cut category (`stateCutReading`). Complete orthonormal opened points of the code letter pass to the pointed
cut category (`stateCutPoints`), and so does their literal passage of every passage of the code past a word
(`stateCutPoints_pass`), past the code in particular (`stateCutPoints_codePass`). The regular fibre of the reading
at the pointed cut category over the roster (`orbitCutRegularFibre`) therefore carries the plain
palette of Lemma 17.16 (`stateCutPlainPalette`): the fibre of the code letter vanishes between
distinct roster labels, and the passage of
the code past the code is the flip of the fibre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {paletteDagger : MonoidalDagger C}
variable {E : Type} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center C} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (Kf : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : C), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [T : N.TensorContractive]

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

local notation "DC" => CStarNorm.monoidalDaggerCompleted (daggerMonoidalOpened Kf passageUnitary) N T
local notation "M" => completedProjectionNorm N
local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

omit [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E] [RightRigidCategory E] in
/-- Additive functors compose, with every instance found by unification. -/
theorem additive_comp_of {Q₁ Q₂ Q₃ : Type*} {c₁ : Category Q₁} {p₁ : Preadditive Q₁} {c₂ : Category Q₂}
    {p₂ : Preadditive Q₂} {c₃ : Category Q₃} {p₃ : Preadditive Q₃} (Φ : Q₁ ⥤ Q₂) (Ψ : Q₂ ⥤ Q₃)
    (hΦ : Φ.Additive) (hΨ : Ψ.Additive) : (Φ ⋙ Ψ).Additive :=
  inferInstance

omit [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E] [RightRigidCategory E] in
/-- Linear functors compose, with every instance found by unification. -/
theorem linear_comp_of {Q₁ Q₂ Q₃ : Type*} {c₁ : Category Q₁} {p₁ : Preadditive Q₁} {l₁ : Linear ℂ Q₁}
    {c₂ : Category Q₂} {p₂ : Preadditive Q₂} {l₂ : Linear ℂ Q₂} {c₃ : Category Q₃} {p₃ : Preadditive Q₃}
    {l₃ : Linear ℂ Q₃} (Φ : Q₁ ⥤ Q₂) (Ψ : Q₂ ⥤ Q₃) (hΦ : Φ.Linear ℂ) (hΨ : Ψ.Linear ℂ) :
    (Φ ⋙ Ψ).Linear ℂ :=
  inferInstance

/-- The functor to the pointed cut category is additive. -/
theorem paletteOrbitCut_additive : (paletteOrbitCut Kf passageUnitary N S).Additive := by
  have h₁ : (CompactOpening.inclusion (centralImage J') F).Additive := inferInstance
  have h₂ : N.toCompleted.Additive := inferInstance
  have h₃ : (projectionIncl (DC)).Additive := inferInstance
  have h₄ : (M).toCompleted.Additive := inferInstance
  have h₅ : (CategoryTheory.Quotient.functor (closedOrbitRel (Jo))).Additive := inferInstance
  have h₆ : (projectionIncl (Dq)).Additive := inferInstance
  exact additive_comp_of _ _ h₁ (additive_comp_of _ _ h₂ (additive_comp_of _ _ h₃
    (additive_comp_of _ _ h₄ (additive_comp_of _ _ h₅ h₆))))

/-- The functor to the pointed cut category is `ℂ`-linear. -/
theorem paletteOrbitCut_linear : (paletteOrbitCut Kf passageUnitary N S).Linear ℂ := by
  have h₁ : (CompactOpening.inclusion (centralImage J') F).Linear ℂ := inferInstance
  have h₂ : N.toCompleted.Linear ℂ := inferInstance
  have h₃ : (projectionIncl (DC)).Linear ℂ := inferInstance
  have h₄ : (M).toCompleted.Linear ℂ := inferInstance
  have h₅ : (CategoryTheory.Quotient.functor (closedOrbitRel (Jo))).Linear ℂ := inferInstance
  have h₆ : (projectionIncl (Dq)).Linear ℂ := inferInstance
  exact linear_comp_of _ _ h₁ (linear_comp_of _ _ h₂ (linear_comp_of _ _ h₃
    (linear_comp_of _ _ h₄ (linear_comp_of _ _ h₅ h₆))))

attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)

/-- **The palette with field lines on states, read in the pointed cut category of a selected orbit**
(Lemma 17.16): a reading whose nonzero read maps generate the unit, followed by the functor to
the pointed cut category. -/
def stateCutReading :
    GeneratedReading (orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point) (statePalette P words) := by
  refine R.comp (paletteOrbitCut Kf passageUnitary N S) ?_ ?_ ?_ ?_
  · exact (paletteOrbitCut_daggerTensor Kf passageUnitary N S).map_adjoint
  · exact (paletteOrbitCut_daggerTensor Kf passageUnitary N S).μ_unitary
  · exact (paletteOrbitCut_daggerTensor Kf passageUnitary N S).ε_unitary
  · intro X Y f h
    exact GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h

/-- The cut reading of a map is the orbit cut of its reading. -/
theorem stateCutReading_G {X Y : Word (PLetter L.period)} (f : (statePalette P words).homSpan X Y) :
    (stateCutReading P words Kf passageUnitary N S R hR).G f = (paletteOrbitCut Kf passageUnitary N S).map (R.G f) :=
  rfl

variable {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **The opened points of the code letter in the pointed cut category**: their images under the functor
to the pointed cut category, read through its unit comparison. -/
def stateCutPoints :
    OpenedPoints (orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point) ((stateCutReading P words Kf passageUnitary N S R hR).w (.letter none)) D :=
  O.map (paletteOrbitCut Kf passageUnitary N S) (paletteOrbitCut_daggerTensor Kf passageUnitary N S)

/-- **The opened points in the pointed cut category pass a passage of the code literally**, for every word `Y`
and every passage `g` of the code past `Y` that they pass literally in the palette. -/
theorem stateCutPoints_pass {Y : Word (PLetter L.period)}
    {g : (statePalette P words).homSpan (.tensor (.letter none) Y) (.tensor Y (.letter none))}
    (hg : PassLiteral P words R O Y g) :
    PassLiteral P words (stateCutReading P words Kf passageUnitary N S R hR)
      (stateCutPoints P words Kf passageUnitary N S R hR O) Y g := by
  unfold PassLiteral stateCutReading stateCutPoints
  intro i
  exact R.wordPass_comp (paletteOrbitCut Kf passageUnitary N S)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).map_adjoint
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).μ_unitary
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h)
    O Y g hg i

/-- **The opened points in the pointed cut category pass the passage of the code past the code
literally**, when they do so in the palette. -/
theorem stateCutPoints_codePass (hKK : CodePassLiteral P words R O) :
    CodePassLiteral P words (stateCutReading P words Kf passageUnitary N S R hR)
      (stateCutPoints P words Kf passageUnitary N S R hR O) :=
  stateCutPoints_pass P words Kf passageUnitary N S R hR O hKK

local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- **The plain palette of the regular fibre of the palette at the pointed cut category**, over the roster
of the selected orbit: field lines, the code letter neutral, the strand `A` even, no readers. -/
abbrev StateCutPlain
    (squares : ∀ {W X : (M).Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g) : Type :=
  PlainPalette (orbitCutRegularFibre S squares (stateCutReading P words Kf passageUnitary N S R hR))
    IsFieldLine StateNeutral StateEven (stateReaders P words)

end SymPlGH.Evaluation.Ordinary.Palette
