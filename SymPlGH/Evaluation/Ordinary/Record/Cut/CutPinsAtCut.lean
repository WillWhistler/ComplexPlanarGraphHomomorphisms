module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAtCentre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreLoop
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPinLaws
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutVacPinPoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutNeutralPoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreConstants
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCutOps
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteAddPass
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The pin facts at the pointed cut category of a selected orbit

See Lemmas 17.27 and 17.19. At the pointed cut category of a selected
orbit, the facts of the scaled pins of the palette at opened points (the read vacuum and the neutral projection, the
grading of the read product, the orthogonal self-adjoint family, and the grade tags with their shifts) give the pin
predicates of the records assembly at the cut (`selCut_vacuumPin_of`, `selCut_pinMul_of`, `selCut_pinFamily_of`,
`selCut_pinTags_of`), for every opened points and neutral points.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading statePalette
  readANorm recordZPointsA PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA
  stateCodeVacuum stateCutReading stateCutPoints stateCutNeutralPt mulReadA PinScales PointsPass)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)

section SelCut


without_info_trees
open scoped Notation.Pd

without_info_trees
open scoped Notation.Wd

without_info_trees
open scoped Notation.OCd

without_info_trees
open scoped Notation.SR

without_info_trees
open scoped Notation.SO

without_info_trees
open scoped Notation.u0

without_info_trees
open scoped Notation.Plr

without_info_trees
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)
  {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

without_info_trees
variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

without_info_trees
variable {Ag : Type} [_root_.Group Ag] (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ag)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] Palette.paletteOrbitCut_additive Palette.paletteOrbitCut_linear

without_info_trees
variable (R : GeneratedReading paletteDagger (statePalette Pd Wd)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)
  {A : G.Even T}
  (ιN : (centralImage J').obj A ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj A))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ A (Aᘁ)) (Kf.vectors.conjugate A (b i)) (b j) = if i = j then 1 else 0)
  (hι : ιN ≫ paletteDagger.adjoint ιN = 𝟙 _) {t₀ : Fin D}
  (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum Pd Wd) = O.pt t₀) {s₀ : ℂ} (hs₀ : s₀ ≠ 0) (hs₀r : star s₀ = s₀)
  (hpinP : paletteDagger.adjoint ιN ≫ ιN = s₀ • statePinA Pd Wd R O t₀)
  (m₀ : A ⊗ A ⟶ A) (hμ : (ιN ⊗ₘ ιN) ≫ mulReadA Pd Wd R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map m₀)
  (η₀ : 𝟙_ (G.Even T) ⟶ A) (hη : unitReadA Pd Wd R ≫ paletteDagger.adjoint ιN =
    Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map η₀)
  (hC : (cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀))ᴴ *
    cupCoord (sectorNeutralMulCoord Kf b m₀) (sectorNeutralUnitCoord Kf b η₀) = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • sectorNeutralMulCoord Kf b m₀)
    (colOf (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀)) 1)
  (hn : star (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) ⬝ᵥ (sN⁻¹ • sectorNeutralUnitCoord Kf b η₀) = n)
  (Zb : (coordAlgebra laws hn).EvenBlocks) (hscale : Palette.pzScale Pd * s₀⁻¹ ^ 20 = sN * star sN)

/-- The read vacuum and the neutral projection at the cut give `CutVacuumPin`. -/
theorem selCut_vacuumPin_of (O' : OpenedPoints (OCd) ((SR).w (Word.letter (none : PLetter Lf.period))) D) {k : ℕ}
    (u' : Fin k → (𝟙_ _ ⟶ (SR).w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (cg : ℂ) (t₀' : Fin D)
    (h1 : (SR).e₀.inv ≫ (SR).G (stateCodeVacuum Pd Wd) = O'.pt t₀')
    (h2 : pointsProj (OCd) u' = cg • statePinA Pd Wd (SR) O' t₀') :
    CutVacuumPin (SR) O' u' cg t₀' :=
  ⟨h1, h2⟩

/-- The grading of the read product by the scaled pins at the cut gives `CutPinMul`. -/
theorem selCut_pinMul_of (O' : OpenedPoints (OCd) ((SR).w (Word.letter (none : PLetter Lf.period))) D) (cg : ℂ)
    (t₀' : Fin D)
    (mulIdx : Fin D → Fin D → Fin D)
    (h1 : unitReadA Pd Wd (SR) ≫ (cg • statePinA Pd Wd (SR) O' t₀') = unitReadA Pd Wd (SR))
    (h2 : GradedMulR Pd Wd (SR) (fun t => cg • statePinA Pd Wd (SR) O' t) mulIdx)
    (hl : ∀ w, mulIdx t₀' w = w) (hr : ∀ w, mulIdx w t₀' = w)
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h) : CutPinMul (SR) O' cg t₀' mulIdx :=
  ⟨h1, h2, hl, hr, hcomm, hassoc, hcancel⟩

/-- The orthogonal self-adjoint family of scaled pins at the cut gives `CutPinFamily`. -/
theorem selCut_pinFamily_of (O' : OpenedPoints (OCd) ((SR).w (Word.letter (none : PLetter Lf.period))) D) (cg c : ℂ)
    (h1 : ∀ g g', (cg • statePinA Pd Wd (SR) O' g) ≫ (cg • statePinA Pd Wd (SR) O' g') =
      if g = g' then cg • statePinA Pd Wd (SR) O' g else 0)
    (h2 : ∑ g, cg • statePinA Pd Wd (SR) O' g = 𝟙 _)
    (h3 : ∀ g, (OCd).adjoint (cg • statePinA Pd Wd (SR) O' g) = cg • statePinA Pd Wd (SR) O' g)
    (hc : c ≠ 0) (hca : c ∈ algNum) : CutPinFamily (SR) O' cg c :=
  ⟨h1, h2, h3, hc, hca⟩

/-- The grade tags at the cut with their shifts and supports give `CutPinTags`. -/
theorem selCut_pinTags_of (O' : OpenedPoints (OCd) ((SR).w (Word.letter (none : PLetter Lf.period))) D) (cg : ℂ)
    {Gl : Type} [CommGroup Gl] [MulAction Gl (OrbitRoster Sel)] (gtr : Fin D → Gl)
    (shift : Fin D → OrbitRoster Sel → OrbitRoster Sel)
    (HG : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      GradeTagsA Pd Wd (SR) (Plr) (fun t => cg • statePinA Pd Wd (SR) O' t) shift)
    (hshift : ∀ t a, shift t a = gtr t • a)
    (hA : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      ∀ t, (Plr).LabelSupport ((SR).pinned O' (Palette.stateReadA Pd Wd) t) (shift t)) :
    CutPinTags (SR) (Plr) O' cg gtr shift :=
  ⟨HG, hshift, hA⟩

end SelCut

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
