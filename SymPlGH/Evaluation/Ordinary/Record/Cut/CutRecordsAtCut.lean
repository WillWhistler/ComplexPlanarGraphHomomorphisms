module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAtCentre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutPinsAtCut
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
# The inputs of the records assembly at the pointed cut category of a selected orbit

See Lemmas 17.27, 17.19 and 17.16.
At the pointed cut category of a selected orbit, the coordinate algebra of the points of a neutral sector has a block
(`selCut_blocks_ne_zero`): the vacuum pin reads as `√d` times the pin of the read vacuum, whose scaled pin is the
projection onto the points of the sector, so the sector has points and the coordinate algebra an even block. The roster
of the orbit is not empty (`orbitRoster_nonempty`). A closed scalar acts at a roster label as its reading at the left
unit point of the label (`selCut_coeffDep`). The inputs at the cut by their producers exist in the plain case
(`selCut_cutRecordAt`).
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "shr" => fun t => (letI := Sel.finiteLabels
  letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
    Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
  rosterShift Sel (τ t))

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

include passageUnitary Sel hR hb hvac hs₀ hpinP squares in
/-- **The coordinate algebra of the neutral sector at the cut has a block**: the vacuum pin reads as `√d` times the
pin of the grade reader at the read vacuum, whose scaled pin is the projection onto the points of the sector, so the
sector has points (`pointsProj_vacPin_ne_zero`), and the coordinate algebra on a nonempty set of coordinates has an
even block (`coordAlgebra_blocks_ne_zero`). -/
theorem selCut_blocks_ne_zero : Zb.r ≠ 0 := by
  have := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  refine Palette.coordAlgebra_blocks_ne_zero laws hn Zb ?_
  exact Palette.pointsProj_vacPin_ne_zero Pd Wd (SR) (u0) hs₀
    (Palette.stateCut_neutralPt_proj Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hpinP)
    (Palette.stateVacPin_read Pd Wd (SR) (SO)
      (Palette.stateCut_vacuum Pd Wd Ssym Kf passageUnitary N Sel R hR O hvac))


omit [NeZero Lf.period] in
/-- **The roster of a selected orbit is not empty**: it has the roster class of the unit label at the base point. -/
theorem orbitRoster_nonempty : Nonempty (OrbitRoster Sel) := by
  let := Sel.finiteLabels
  let := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
    Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
  let : Fintype (Palette.OrbitPoint Sel) := (Set.finite_range (fun a : Ag => a • Sel.point)).fintype
  exact ⟨(completedOrbitCutLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
    Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point).rosterAt
      (completedOrbitUnitPointChart (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
        Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point) 1
      ⟨Sel.point, MulAction.mem_orbit_self _⟩⟩

/-- **The scalars of the closed scalars at the roster labels depend only on the left unit point**
(Lemmas 17.16 and 17.19): at a roster label a closed scalar of the pointed cut category acts as its
reading at the left unit
point of the label. -/
theorem selCut_coeffDep : CutCoeffDep (Plr) (Palette.rosterLeftPoint Sel) := by
  unfold CutCoeffDep
  exact fun E => ⟨fun z => orbitCutRead Sel E z, fun b =>
    PointedLabels.coeff_eq _ _ (rosterCut_leftUnit Sel squares b E)⟩

/-- **The cup weights of the record cup at a selected orbit average through the left unit point**
(Lemmas 17.19 and 17.26): under the hypotheses of `recordZCut_cupWeight_average_of` on the grade
factors, the weighted sum of every
function of the left unit point is `D z` times its average over the roster. -/
theorem selCut_cupAvg (Z : Palette.ZChart Pd Wd) (s₀ z : ℂ) (τ : Fin D → Ag) (hτ : Function.Bijective τ)
    (HG : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      GradeTagsA Pd Wd (SR) (Plr) (Palette.stateCutGradeOf Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀) (shr))
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (Palette.stateCupA Pd Wd)) ≫
      ((R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
          (Word.letter (some CompiledLetter.even : PLetter Lf.period))).hom ≫
        ((s₀ • statePinA Pd Wd R O t) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
          (R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
            (Word.letter (some CompiledLetter.even : PLetter Lf.period))).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (Palette.stateCupA Pd Wd)) = z • 𝟙 _)
    (x₀ : OrbitRoster Sel) :
    haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    CutCupAvg (SR) (Plr) Z x₀ (Palette.rosterLeftPoint Sel) (((Fintype.card (Fin D) : ℕ) : ℂ) * z) := by
  unfold CutCupAvg
  exact fun g => Palette.recordZCut_cupWeight_average_of _ _ Ssym Kf passageUnitary N Sel R hR O Z squares s₀ z HG
    τ hτ (fun _ _ => rfl) hpal x₀ g

include hb hι hvac hs₀ hs₀r hpinP hμ hη hC hscale squares laws hn Zb in
/-- **The inputs of the records assembly at the cut in the plain case at a selected orbit**
(Lemmas 17.27 and 17.19, Lemma 17.16): at the pointed cut category of a selected orbit, for points
of a neutral sector passing the
crossings literally whose range projection is the scaled pin of the vacuum grade, grades the read product and fixes
the read unit, the inputs at the cut by their producers (`CutRecordAt`) exist. The blocks of the coordinate algebra
have one nonzero dimension (`stateCut_blockDim`), the centre projection has a chart with algebraic entries
(`stateCut_exists_zChart`), the blocks have matrix units (`stateCut_stateMatrixUnits`), the scaled pins at the cut are
the grade tags of the roster (`stateCut_gradeTagsA_of_pins`), the closed scalars act at a roster label as their
reading at its left unit point (`selCut_coeffDep`), and the cup weights of the record cup average over the left unit
points (`recordZCut_cupWeight_average_of`); the rest is `cutRecordAt_of_centre`. -/
theorem selCut_cutRecordAt (hpass : PointsPass (SR) (u0)) {mN : ℕ} (hsNe : sN = ((Real.sqrt mN : ℝ) : ℂ))
    (hsN : sN ≠ 0) (hs₀d : s₀ = ((Real.sqrt (Pd).atoms.d : ℝ) : ℂ))
    (hgrL : ((paletteDagger.adjoint ιN ≫ ιN) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
        mulReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
      ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA Pd Wd R)
    (hgrR : (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ◁ (paletteDagger.adjoint ιN ≫ ιN)) ≫
        mulReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) =
      ((paletteDagger.adjoint ιN ≫ ιN) ⊗ₘ (paletteDagger.adjoint ιN ≫ ιN)) ≫ mulReadA Pd Wd R)
    (hηP : unitReadA Pd Wd R ≫ (paletteDagger.adjoint ιN ≫ ιN) = unitReadA Pd Wd R)
    {mulIdx : Fin D → Fin D → Fin D}
    (hgm₀ : GradedMulR Pd Wd R (fun t => s₀ • statePinA Pd Wd R O t) mulIdx)
    (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
    (hunit₀ : unitReadA Pd Wd R ≫ (s₀ • statePinA Pd Wd R O t₀) = unitReadA Pd Wd R)
    (hcomp₀ : ∀ g g', (s₀ • statePinA Pd Wd R O g) ≫ (s₀ • statePinA Pd Wd R O g') =
      if g = g' then s₀ • statePinA Pd Wd R O g else 0)
    (htot₀ : ∑ g, s₀ • statePinA Pd Wd R O g = 𝟙 _)
    (hadj₀ : ∀ g, paletteDagger.adjoint (s₀ • statePinA Pd Wd R O g) = s₀ • statePinA Pd Wd R O g)
    {c : ℂ} (hc : c ≠ 0) (hca : c ∈ algNum) (hadd₀ : Palette.AddPassLiteral Pd Wd R O c mulIdx)
    (hKK : Palette.CodePassLiteral Pd Wd R O)
    (hlet : ∀ y, Palette.PassLiteral Pd Wd R O (.letter (some y)) (Palette.stateCodePassage Pd Wd (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral Pd Wd R O) (hcounit : Palette.CounitPassLiteral Pd Wd R O)
    (τ : Fin D → Ag) (hτ : Function.Bijective τ)
    (hA : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      ∀ t, (Plr).LabelSupport ((SR).pinned (SO) (Palette.stateReadA Pd Wd) t) ((shr) t))
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl (OrbitRoster Sel)]
    (gtr : Fin D → Gl) (hgtr : Function.Bijective gtr) (hshift : ∀ t (a : OrbitRoster Sel), (shr) t a = gtr t • a)
    (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    (hcup : haveI := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      CupStandard ((SR).regularFibre (Plr)) (Palette.stateCupA Pd Wd))
    {z : ℂ} (hz : z ≠ 0)
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (Palette.stateCupA Pd Wd)) ≫
      ((R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
          (Word.letter (some CompiledLetter.even : PLetter Lf.period))).hom ≫
        ((s₀ • statePinA Pd Wd R O t) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))) ≫
          (R.e (Word.letter (some CompiledLetter.even : PLetter Lf.period))
            (Word.letter (some CompiledLetter.even : PLetter Lf.period))).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (Palette.stateCupA Pd Wd)) = z • 𝟙 _) :
    Nonempty (CutRecordAt.{0, 0} Lf hdiag scale frt hr₀ hrh₀ hW₀) := by
  have := Palette.orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  have hcross := Palette.crossFlips_of_pass hpass
  have horth := Palette.stateCut_pointsOrth Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b hb hι
  have hpin := Palette.stateCut_pinScales Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hvac hs₀ hpinP
  have hc' : star s₀⁻¹ = s₀⁻¹ := by rw [star_inv₀, hs₀r]
  have hmul := Palette.stateCut_mulCoords Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b m₀ hμ
  have hunit := Palette.stateCut_unitCoords Pd Wd Ssym Kf passageUnitary N Sel R hR ιN b η₀ hη
  have hsNr : star sN = sN := by rw [hsNe, Complex.star_def, Complex.conj_ofReal]
  have hm := selCut_blocks_ne_zero Ssym Kf passageUnitary N Sel R hR O squares ιN b hb hvac hs₀ hpinP m₀ η₀ laws hn Zb
  have hD0 : NeZero D := ⟨(Fin.pos t₀).ne'⟩
  obtain ⟨Dk, hD, hk⟩ := Palette.stateCut_blockDim Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hι hvac hs₀ hs₀r
    hpinP m₀ hμ η₀ hη hC laws hn Zb hscale hcross hsN
  obtain ⟨Z, hZ, hZalg⟩ := Palette.stateCut_exists_zChart Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hι hvac
    hs₀ hs₀r hpinP m₀ hμ η₀ hη hC laws hn Zb hscale hcross hk
  obtain ⟨cc, f, hf, hkB, hblk, hfc, -⟩ := Palette.stateCut_stateMatrixUnits Pd Wd Ssym Kf passageUnitary N Sel R hR
    ιN b hb hι m₀ hμ η₀ hη hgrL hgrR hηP laws hn hsNr hsN Zb hk
  have hB : NeZero (Nat.sqrt Dk) := ⟨fun h0 => hD (by
    have e := (hk ⟨0, Nat.pos_of_ne_zero hm⟩).symm.trans (hkB ⟨0, Nat.pos_of_ne_zero hm⟩)
    rw [e, h0]
    rfl)⟩
  have HG' := Palette.stateCut_gradeTagsA_of_pins Pd Wd Ssym Kf passageUnitary N Sel R hR O squares s₀ (shr)
    (fun t => (hcomp₀ t t).trans (ite_eq_left rfl)) (fun t s h => (hcomp₀ t s).trans (ite_eq_right h)) hadj₀ htot₀
    (fun t => Palette.stateCut_mapPin_labelSupport Pd Wd Ssym Kf passageUnitary N Sel R hR O squares t (hA t))
  have HG := Eq.mp (congrArg (fun x => GradeTagsA Pd Wd (SR) (Plr) x (shr))
    (funext (Palette.stateCut_gradeOf_eq Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀))) HG'
  have hqw : ((Fintype.card (Fin D) : ℕ) : ℂ) * z ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by rw [Fintype.card_fin]; exact (Fin.pos t₀).ne')) hz
  have a1 := Palette.stateCut_vacuum Pd Wd Ssym Kf passageUnitary N Sel R hR O hvac
  have a2 := Palette.stateCut_neutralPt_proj Pd Wd Ssym Kf passageUnitary N Sel R hR O ιN b hb hpinP
  have a3 := Palette.stateCut_pins_unitNeutral Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ hunit₀
  have a4 := Palette.stateCut_pins_gradedMulR Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ hgm₀
  have a5 := Palette.stateCut_pins_comp Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ hcomp₀
  have a6 := Palette.stateCut_pins_total Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ htot₀
  have a7 := Palette.stateCut_pins_adj Pd Wd Ssym Kf passageUnitary N Sel R hR O s₀ hadj₀
  have a8 := Palette.stateCutPoints_add Pd Wd Kf passageUnitary N Sel R hR O hadd₀
  have a9 := Palette.stateCutPoints_codePass Pd Wd Kf passageUnitary N Sel R hR O hKK
  have a10 := fun y => Palette.stateCutPoints_pass Pd Wd Kf passageUnitary N Sel R hR O (hlet y)
  have a11 := Palette.stateCutPoints_copy Pd Wd Kf passageUnitary N Sel R hR O hcopy
  have a12 := Palette.stateCutPoints_counit Pd Wd Kf passageUnitary N Sel R hR O hcounit
  have a13 := orbitRosterPointed_hasDual Sel squares
  have a14 := selCut_coeffDep Ssym Kf passageUnitary N Sel squares
  have a15 := selCut_cupAvg Ssym Kf passageUnitary N Sel R hR O squares Z s₀ z τ hτ HG' hpal
    (Classical.choice (orbitRoster_nonempty Ssym Kf passageUnitary N Sel))
  have pV := selCut_vacuumPin_of Ssym Kf passageUnitary N Sel R hR (SO) (u0) s₀ t₀ a1 a2
  have pM := selCut_pinMul_of Ssym Kf passageUnitary N Sel R hR (SO) s₀ t₀ mulIdx a3 a4 hl hr hcomm hassoc hcancel
  have pF := selCut_pinFamily_of Ssym Kf passageUnitary N Sel R hR (SO) s₀ c a5 a6 a7 hc hca
  have pT := selCut_pinTags_of Ssym Kf passageUnitary N Sel R hR squares (SO) s₀ gtr (shr) HG hshift hA
  have A := cutRecordAt_of_centre (SR) (Plr) (SO) laws hn Zb horth hmul hunit hpin hc' hpass hC hscale hsNe hsN hm hk
    hD Z hZalg hZ hs₀ hs₀d pV pM pF a8 a9 a10 a11 a12 f hf hkB hblk cc hfc gtr hgtr htm ht₀ pT a13 hcup
    (Classical.choice (orbitRoster_nonempty Ssym Kf passageUnitary N Sel)) (Palette.OrbitPoint Sel)
    (Palette.rosterLeftPoint Sel) hqw a14 a15
  exact A

end SelCut

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
