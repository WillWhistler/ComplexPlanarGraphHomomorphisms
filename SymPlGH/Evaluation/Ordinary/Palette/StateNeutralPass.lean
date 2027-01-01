module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralPoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateStrandCross
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutNeutralPass
public import SymPlGH.Evaluation.Symmetric.ExtrasCenter
public import SymPlGH.Evaluation.Symmetric.ExtrasComparison
public import SymPlGH.Evaluation.Symmetric.ExtrasReadCrossing

/-!
# The neutral sector passes the read crossings of the strand

Lemma 17.19 (the centre passes literally after the opening), Lemma 17.16 (the central functor from
`ℰ`), Lemma 17.15. When the passage of the typed family past the word of a letter is the cabled
crossing of the strand, the read
crossing of the strand past the letter in the component with the extras is the braiding of the unit component past the
word of the letter, carried to the strand range and to the range of the letter (`stateComponent_strandCross`, from the
ambient identity `stateAmbient_strandCross`). Cut down by the neutral grade projector on the strand, it is the corner of
the passage of the neutral part past the range of the letter (`stateNeutral_strandCrossC`), so the inclusion of the
neutral part into the strand of the palette with the extras intertwines its half-braiding by the extras with the read
crossing (`stateNeutral_strandCrossPass`). Through the identification of the central image of the plus part with its
inclusion, the neutral sector of the central functor of the plus part intertwines its half-braiding with the read
crossings (`stateNeutral_extrasPass`), and its points at the pointed cut category pass the read crossings of the strand
literally (`stateNeutralCut_pointsPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] projectionInclMonoidal toExtComponentMonoidal CompactOpening.inclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

set_option quotPrecheck false in
local notation "χs" => stateDatum P words Kc hG char

set_option quotPrecheck false in
local notation "Rcom" => stateComponentReading P words Kc hG char D₁

set_option quotPrecheck false in
local notation "Rpal" => statePaletteReading P words Kc hG char D₁

set_option quotPrecheck false in
local notation "Ramb" => stateAmbientReading P words

/-- **The read crossing of the strand past a letter in the component with the extras** (Section 17)
is the braiding of the unit component past the word of the letter, carried to the strand range by the identification
of the strand ranges and to the range of the letter by the retraction onto its word, when the passage of the typed
family past the word of the letter is the cabled crossing of the strand. -/
theorem stateComponent_strandCross (y : PLetter L.period)
    (hcr : Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
        (letterWordL P (some CompiledLetter.even)) (letterWordL P y)) :
    ((Rcom).e αA (.letter y)).inv ≫ (Rcom).G (stateLetterCross P words (some CompiledLetter.even) y) ≫
        ((Rcom).e (.letter y) αA).hom =
      ((toComponent₂ χs).map ((Extension.ι₂ (χs).ext).map (strandRangeIso (Φ := Φ) P words).inv) ⊗ₘ
          toWordQ₂ (χ := χs) ((Ramb).w (.letter y))) ≫
        braidQ₂ ((toComponent χs).obj Kc.openedStrand) (wQ Kc χs ((Ramb).w (.letter y)).obj.X.word) ≫
        (fromWordQ₂ (χ := χs) ((Ramb).w (.letter y)) ⊗ₘ
          (toComponent₂ χs).map ((Extension.ι₂ (χs).ext).map (strandRangeIso (Φ := Φ) P words).hom)) :=
  (readingToComponent₂_cross χs D₁ Ramb (stateLetterCross P words (some CompiledLetter.even) y)).trans
    ((inComponent₂_comp₃ χs _ _ _).symm.trans
      ((congrArg (inComponent₂ χs) (stateAmbient_strandCross P words y hcr)).trans
        (toComponent₂_crossForm χs (strandRangeIso (Φ := Φ) P words) ((Ramb).w (.letter y)))))

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char))
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

set_option quotPrecheck false in
local notation "P₁" => (G.grades.projection 1).app ((toComponent χs).obj Kc.openedStrand)

set_option quotPrecheck false in
local notation "sRh" => (toComponent₂ χs).map ((Extension.ι₂ (χs).ext).map (strandRangeIso (Φ := Φ) P words).hom)

set_option maxHeartbeats 400000 in
/-- **The read crossing of the strand, cut down by the neutral grade projector, is the corner of the passage of the
neutral part** (Section 17): in the component with the extras, the neutral grade projector of the
strand followed by the identification of the strand ranges, beside the range of a letter, followed by the read crossing,
is the corner of the passage of the neutral part past the range of the letter followed by the same map. -/
theorem stateNeutral_strandCrossC (y : PLetter L.period)
    (hsa : (Kc.componentDagger χs).adjoint P₁ = P₁)
    (hcr : Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
        (letterWordL P (some CompiledLetter.even)) (letterWordL P y)) :
    (((toExtComponent χs).map P₁ ≫ sRh) ⊗ₘ 𝟙 ((Rcom).w (.letter y))) ≫
      (((Rcom).e αA (.letter y)).inv ≫ (Rcom).G (stateLetterCross P words (some CompiledLetter.even) y) ≫
        ((Rcom).e (.letter y) αA).hom) =
      hbQ₂ (stateNeutralObj P words Kc hG char G hsa) ((Rpal).w (.letter y)) ≫
        (𝟙 ((Rcom).w (.letter y)) ⊗ₘ ((toExtComponent χs).map P₁ ≫ sRh)) := by
  have hh : sRh ≫ (toComponent₂ χs).map ((Extension.ι₂ (χs).ext).map (strandRangeIso (Φ := Φ) P words).inv) =
      𝟙 _ :=
    inComponent₂_hom_inv χs (strandRangeIso (Φ := Φ) P words)
  exact (congrArg (fun z => (((toExtComponent χs).map P₁ ≫ sRh) ⊗ₘ 𝟙 ((Rcom).w (.letter y))) ≫ z)
    (stateComponent_strandCross P words Kc hG char D₁ y hcr)).trans
    (corner_cross _ (toExt_idem _ (G.grades.idempotent _ 1)) _ _ hh _ _ _ (passQ₂_commute _ _))

set_option maxHeartbeats 400000 in
/-- **The inclusion of the neutral part into the strand intertwines its half-braiding by the extras with the read
crossing of the strand past every letter** (Section 17), in the palette with the extras, when the
passage of the typed family past the word of the letter is the cabled crossing of the strand. -/
theorem stateNeutral_strandCrossPass (y : PLetter L.period) (hZ : ZeroGradePasses χs G)
    (hsa : (Kc.componentDagger χs).adjoint P₁ = P₁)
    (hcr : Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
        (letterWordL P (some CompiledLetter.even)) (letterWordL P y)) :
    ((stateNeutralIncl₂ hsa ≫ stateStrandOut P words Kc hG char) ▷ (Rpal).w (.letter y)) ≫
      (((Rpal).e αA (.letter y)).inv ≫ (Rpal).G (stateLetterCross P words (some CompiledLetter.even) y) ≫
        ((Rpal).e (.letter y) αA).hom) =
      (hbIso G hZ (stateNeutralObj P words Kc hG char G hsa) (G.grades.idempotent _ 1) ((Rpal).w (.letter y))).hom ≫
        ((Rpal).w (.letter y) ◁ (stateNeutralIncl₂ hsa ≫ stateStrandOut P words Kc hG char)) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  exact (GeneratedReading.toProjections_whiskerCross_f Rcom
    (stateComponentReading_unitDetects P words Kc hG char D₁) (palette₂_unit_live χs)
    (stateNeutralIncl₂ hsa ≫ stateStrandOut P words Kc hG char)
    (stateLetterCross P words (some CompiledLetter.even) y)).trans
    (stateNeutral_strandCrossC P words Kc hG char D₁ G y hsa hcr)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11
attribute [local instance] extrasJBraided

variable (hZ : ZeroGradePasses (stateDatum P words Kc hG char) G)
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))
  (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _)

set_option quotPrecheck false in
local notation "τN" => (extrasτ G T' hZ).hom.app (stateNeutralEven hsa htw)

set_option quotPrecheck false in
local notation "ιg" => stateNeutralIncl₂ hsa ≫ stateStrandOut P words Kc hG char

set_option maxHeartbeats 1000000 in
/-- **The neutral sector of the central functor of the plus part intertwines its half-braiding with the read crossings
of the strand** Lemmas 17.15, 17.16 and 17.19: its inclusion into the strand of the palette with the
extras, through the identification of the central image with the inclusion of the plus part, followed by the read
crossing of the strand past a letter, is its half-braiding followed by the same inclusion, when the passage of the typed
family past the word of every letter is the cabled crossing of the strand. -/
theorem stateNeutral_extrasPass
    (hcr : ∀ y : PLetter L.period, Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
        (letterWordL P (some CompiledLetter.even)) (letterWordL P y))
    (y : PLetter L.period) :
    (stateNeutralι D₁ (extrasτ G T' hZ) hsa htw ▷ (Rpal).w (.letter y)) ≫
      (((Rpal).e αA (.letter y)).inv ≫ (Rpal).G (stateLetterCross P words (some CompiledLetter.even) y) ≫
        ((Rpal).e (.letter y) αA).hom) =
      (centralPassage (extrasJ G T' hZ) (stateNeutralEven hsa htw) ((Rpal).w (.letter y))).hom ≫
        ((Rpal).w (.letter y) ◁ stateNeutralι D₁ (extrasτ G T' hZ) hsa htw) := by
  have hC := stateNeutral_strandCrossPass P words Kc hG char D₁ G y hZ hsa (hcr y)
  have hE := extras_passage_hbIso G T' hZ (stateNeutralEven hsa htw) ((Rpal).w (.letter y))
  exact (congrArg (· ≫ (((Rpal).e αA (.letter y)).inv ≫
      (Rpal).G (stateLetterCross P words (some CompiledLetter.even) y) ≫ ((Rpal).e (.letter y) αA).hom))
    (MonoidalCategory.comp_whiskerRight τN (ιg) ((Rpal).w (.letter y)))).trans
    ((Category.assoc _ _ _).trans
      ((congrArg ((τN ▷ (Rpal).w (.letter y)) ≫ ·) hC).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ ((Rpal).w (.letter y) ◁ (ιg))) hE.symm).trans
            ((Category.assoc _ _ _).trans
              (congrArg ((centralPassage (extrasJ G T' hZ) (stateNeutralEven hsa htw) ((Rpal).w (.letter y))).hom ≫ ·)
                (MonoidalCategory.whiskerLeft_comp ((Rpal).w (.letter y)) τN (ιg)).symm))))))

variable {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage (extrasJ G T' hZ)) Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage (extrasJ G T' hZ) X Y).hom =
      (centralPassage (extrasJ G T' hZ) X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
    (Kf.vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0)

include hb in
/-- **The points of the neutral sector of the central functor of the plus part pass the read crossings of the strand
literally at the pointed cut category** (Lemmas 17.19 and 17.16 and Theorem 13.16), when the passage
of the typed family past
the word of every letter is the cabled crossing of the strand. -/
theorem stateNeutralCut_pointsPass
    (hcr : ∀ y : PLetter L.period, Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
        (letterWordL P (some CompiledLetter.even)) (letterWordL P y)) :
    PointsPass (stateCutReading P words Kf passageUnitary N S Rpal
        (statePaletteReading_unitDetects P words Kc hG char D₁))
      (stateCutNeutralPt P words Ssym Kf passageUnitary N S Rpal
        (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralι D₁ (extrasτ G T' hZ) hsa htw) b) :=
  stateCut_pointsPass P words Ssym Kf passageUnitary N S Rpal
    (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralι D₁ (extrasτ G T' hZ) hsa htw) b hb
    (stateNeutral_extrasPass P words Kc hG char D₁ G hZ hsa htw hcr)

end SymPlGH.Evaluation.Ordinary.Palette
