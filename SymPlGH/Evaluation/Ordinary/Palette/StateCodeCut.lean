module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeOps

/-!
# The code maps of the palette with field lines on states are literal at the opened points of the cut

At the opened points the passages are literal, so at fixed tags these tracks are deleted
(Lemmas 17.15, 17.16 and 17.27). In the pointed cut category of a
selected orbit every passage of the code reads as the half-braiding of the sum of units of the opened points
(`statePassage_central`, `stateCutPoints_pass`), and code maps whose passages read as that half-braiding, whose copy
copies the opened points and whose counit reads them one are literal at central opened points
(`GeneratedReading.opsLiteral_of_central`). So the code maps `stateCodeOps` are literal at the opened points of the
code letter in the regular fibre over the roster (`stateCut_opsLiteral`, at the code fibre `stateCutCodeFibre` of
every plain palette over the roster, such as `stateCutPlainPalette`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.GeneratedReading

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (CodeOps OpsLiteral)

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (PP : Ordinary.PlainPalette (R.regularFibre P) line neutral evenSort reader)

/-- **The code maps are literal at central opened points** Section 13, Lemma 17.15 and Theorem 17.23
whose half-braiding reads
every passage of the code, which the copy of the code copies and its counit reads one. -/
theorem opsLiteral_of_central (Z : CentralPoints d (R.w (.letter none)) D) (O : CodeOps F)
    (hKY : ∀ y, R.G (O.crossKYH y) = (R.e (.letter none) (.letter (some y))).hom ≫
      (Z.half (R.w (.letter (some y)))).hom ≫ (R.e (.letter (some y)) (.letter none)).inv)
    (hKK : R.G O.crossKKH = (R.e (.letter none) (.letter none)).hom ≫
      (Z.half (R.w (.letter none))).hom ≫ (R.e (.letter none) (.letter none)).inv)
    (hcopy : ∀ i, Z.pt i ≫ R.G O.copyH =
      (λ_ (𝟙_ Q)).inv ≫ (Z.pt i ⊗ₘ Z.pt i) ≫ (R.e (.letter none) (.letter none)).inv)
    (hcounit : ∀ i, Z.pt i ≫ R.G O.counitH = R.e₀.inv) :
    OpsLiteral (R.openedCodeFibre P Z.toOpenedPoints PP) O :=
  ⟨fun y => R.crossKY_literal P PP Z y _ (hKY y), R.crossKK_literal P PP Z _ hKK,
    R.copy_literal P Z.toOpenedPoints PP _ hcopy, R.counit_literal P Z.toOpenedPoints PP _ hcounit⟩

end SymPlGH.Evaluation.Symmetric.GeneratedReading

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (CodeOps OpsLiteral RReal CodeFibre)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

section Cut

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
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

local notation "M" => completedProjectionNorm N
local notation "act" => completedUnitAction (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Lq" => completedOrbitCutLabels (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)
  (squares : ∀ {W X : (completedProjectionNorm N).Completed} (f : W ⟶ X),
    ∃ g : W ⟶ W, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
  (Pp : StateCutPlain P words Kf passageUnitary N S R hR squares)

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
