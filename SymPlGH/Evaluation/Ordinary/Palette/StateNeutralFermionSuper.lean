module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralFermionFrame
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralFermionLaws
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralSectorCut
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralPass
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCentralPackage
public import SymPlGH.Evaluation.Symmetric.FermionSelectionCutRes
public import SymPlGH.Evaluation.Symmetric.ExtrasCutUnitSpan
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutCentral
public import SymPlGH.Evaluation.Ordinary.Palette.Notation

/-!
# Central super points of the strand at the fermionic cut with their laws

Lemma 17.16 (`N^+ = 1^(+m)` and `N^- = f^(+m')` in `Z(C_2)`),
Lemma 17.19. The neutral part of the strand carries its
half-braiding by the extras; its image at the pointed cut category carries the image half-braiding and is resolved by
the unit and the cut fermion (`cutImage_resolution_neutral`). Its inclusion into the read strand intertwines the
half-braiding with the read crossings (`stateNeutral_strandCrossPass`). With the points of the image spanned by
central points, its arrows from a braided cut fermion spanned by central arrows, and the read product and unit central
on the image, the read strand has super points resolving the range projection of the image of the neutral sector,
passing the read crossings literally (even points) and with the braiding of the fermion (odd points), whose rescaled
coordinates `√|Γ| M`, `e/√|Γ|` form a special dagger Frobenius matrix algebra whose unit has squared norm the
dimension, when the read COPY cup is standard at the cut (`exists_stateCutSuperPoints`).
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
local notation "χ" => stateDatum P words Kc hG char

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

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

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (hτ : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
  (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))

local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
local notation "OCt" => OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "DKs" => GradeProjectors.karoubi (GradeProjectors.opened (G.paletteGrades.evenCenter T') Ssym.fib
  G.paletteGrades (GradeProjectors.evenCenter_neutral G.paletteGrades T'))
set_option quotPrecheck false in
local notation "Hs" => mapOpened (centralImage (G.paletteGrades.evenCenter T')) (centralImage J')
  (paletteInclusion χ) τ Ssym.fib


set_option quotPrecheck false in
local notation "SRK" => stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁)

set_option quotPrecheck false in
local notation "ιc" => (paletteOrbitCut Kf passageUnitary N S).map (stateNeutralSector P words Kc hG char D₁ G hsa)

set_option quotPrecheck false in
local notation "ιS" => stateCutSector P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralSector P words Kc hG char D₁ G hsa)

set_option quotPrecheck false in
local notation "NO" => (paletteOrbitCut Kf passageUnitary N S).obj ((paletteInclusion χ).obj
  (stateNeutralObj P words Kc hG char G hsa))

variable (hZ : CodeOpeningData.ZeroGradePasses (stateDatum P words Kc hG char) G)
  (hJ : ExtrasPassages P words Kc hG char G τ hZ)

open scoped Notation.bS Notation.tS Notation.bN

set_option maxHeartbeats 400000 in
set_option Elab.async false in
include hZ in
/-- **The neutral sector intertwines the half-braiding by the extras with the read crossings of the strand**, when the
passage of the typed family past the word of the letter is the cabled crossing of the strand. -/
theorem stateNeutralSector_extrasCross
    (hcr : ∀ y : PLetter L.period, Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
        (letterWordL P (some CompiledLetter.even)) (letterWordL P y)) (y : PLetter L.period) :
    (stateNeutralSector P words Kc hG char D₁ G hsa ▷ (statePaletteReading P words Kc hG char D₁).w (.letter y)) ≫
      ((statePaletteReading P words Kc hG char D₁).e αA (.letter y)).inv ≫
        (statePaletteReading P words Kc hG char D₁).G (stateLetterCross P words (some CompiledLetter.even) y) ≫
          ((statePaletteReading P words Kc hG char D₁).e (.letter y) αA).hom =
      ((bS).β ((statePaletteReading P words Kc hG char D₁).w (.letter y))).hom ≫
        ((statePaletteReading P words Kc hG char D₁).w (.letter y) ◁ stateNeutralSector P words Kc hG char D₁ G hsa) :=
  have h := stateNeutral_strandCrossPass P words Kc hG char D₁ G y hZ hsa (hcr y)
  have e := CodeOpeningData.extrasHalfBraiding_β_hom G hZ (stateNeutralObj P words Kc hG char G hsa)
    (CodeOpeningData.extras_grade_of_homogeneous G (stateNeutralObj_homogeneous hsa)) (G.grades.idempotent _ 1)
    ((statePaletteReading P words Kc hG char D₁).w (.letter y))
  h.trans (congrArg (· ≫ _) e.symm)

set_option maxHeartbeats 400000 in
set_option Elab.async false in
include hZ hJ in
/-- **The image of the neutral part of the strand at the pointed cut category is resolved by the unit and every cut
fermion with the object of the cut of the neutral fermion label.** -/
theorem stateNeutral_cutResolution (hS : StructuralPointedPalette Ssym)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)))
    (hf : NeutralFermionLabel Ssym fl)
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (Hs)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) (hcf : cf.obj = orbitLabelCut S fl) (cf' : CutFermion S squares)
    (hobj : cf'.obj = cf.obj) :
    FiniteResolution (fun s : Bool => if s then cf'.obj else 𝟙_ (OCt)) NO :=
  cutImage_resolution_neutral Ssym (paletteInclusion χ) J' τ Kf passageUnitary N S
    (stateCut_extrasPassage P words Kc hG char G τ hZ hJ) hS fl hf (stateNeutralObj P words Kc hG char G hsa)
    (stateNeutralObj_karoubi_neutral P words Kc hG char G Ssym hsa) hL squares cf' (hobj.trans hcf)

/-- **The adjoint of an arrow under a monoidal dagger**, as a function of the arrow. -/
abbrev daggerAdjoint {C : Type} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    (d : MonoidalDagger C) {X Y : C} (f : X ⟶ Y) : Y ⟶ X :=
  d.adjoint f

set_option hygiene false in
/-- The scalar action on the arrows of the linear cut category, with its instance path given. -/
local notation:73 c:74 " •ₗ " f:73 => @HSMul.hSMul ℂ _ _ (@instHSMul ℂ _ (@SMulZeroClass.toSMul ℂ _
  (@AddZero.toZero _ (@AddZeroClass.toAddZero _ (@AddMonoid.toAddZeroClass _ (@SubNegMonoid.toAddMonoid _
    (@AddGroup.toSubNegMonoid _ (@AddCommGroup.toAddGroup _ (Preadditive.homGroup _ _)))))))
  (@DistribSMul.toSMulZeroClass ℂ _ (@AddMonoid.toAddZeroClass _ (@SubNegMonoid.toAddMonoid _
    (@AddGroup.toSubNegMonoid _ (@AddCommGroup.toAddGroup _ (Preadditive.homGroup _ _)))))
    (@DistribMulAction.toDistribSMul ℂ _ (@Semiring.toMonoid _ Complex.instSemiring)
      (@SubNegMonoid.toAddMonoid _ (@AddGroup.toSubNegMonoid _ (@AddCommGroup.toAddGroup _ (Preadditive.homGroup _ _))))
      (@Module.toDistribMulAction ℂ _ Complex.instSemiring (@AddCommGroup.toAddCommMonoid _ (Preadditive.homGroup _ _))
        (Linear.homModule _ _)))))) c f

set_option maxHeartbeats 250000 in
include hK hr hlabel hZ hJ in
/-- **Central super points of the read strand at the fermionic cut with their passages and laws**
(Lemmas 17.16 and 17.19): when the passage of the typed family past the word of every letter is the
cabled crossing of the strand,
the points of the image of the neutral part are spanned by central points, its arrows from a braided cut fermion
`f′` (with the object of `f`) by central arrows, and the read product and unit are central on the image, the
read strand has even and odd super points resolving the range projection of the image of the neutral sector,
passing the read crossings literally and with the braiding of `f′`, whose rescaled coordinates `√|Γ| M`,
`e/√|Γ|` form a special dagger Frobenius matrix algebra with a unit of squared norm the dimension, when the read
COPY cup is standard at the cut. -/
theorem exists_stateCutSuperPoints
    (hcr : ∀ y : PLetter L.period, Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
        (letterWordL P (some CompiledLetter.even)) (letterWordL P y))
    (hS : StructuralPointedPalette Ssym)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)))
    (hf : NeutralFermionLabel Ssym fl)
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (Hs)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) (hcf : cf.obj = orbitLabelCut S fl)
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre S squares (SRK)) (stateCupA P words)) :
    ∃ (cf' : CutFermion S squares) (_ : cf'.obj = cf.obj) (B : FermionBraiding (OCd) cf'.obj cf'.square)
      (m m' : ℕ) (U : Fin m → (𝟙_ OCt ⟶ (SRK).w αA)) (V : Fin m' → (cf'.obj ⟶ (SRK).w αA))
      (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
      SuperPoints (OCd) cf'.square (daggerAdjoint (OCd) (ιc) ≫ ιc) U V (mulReadA P words (SRK))
        (unitReadA P words (SRK)) M e ∧
      PointsPass (SRK) U ∧
      (∀ (y : PLetter L.period) (j : Fin m'), (SRK).OddPointPasses B.toHalfBraiding (V j)
        ((SRK).G (stateLetterCross P words (some CompiledLetter.even) y))) ∧
      (∀ g : (SRK).w αA ⟶ (SRK).w αA, CentralHom (bN) (bN) (ιS ≫ g ≫ daggerAdjoint (OCd) (ιS)) →
        ∀ i k, ∃ t : ℂ, U i ≫ g ≫ daggerAdjoint (OCd) (U k) = t •ₗ 𝟙 (𝟙_ OCt)) ∧
      (∀ g : (SRK).w αA ⟶ (SRK).w αA, CentralHom (bN) (bN) (ιS ≫ g ≫ daggerAdjoint (OCd) (ιS)) →
        ∀ j l, ∃ t : ℂ, V j ≫ g ≫ daggerAdjoint (OCd) (V l) = t •ₗ 𝟙 cf'.obj) ∧
      ∃ (n : ℕ) (eqv : Fin m ⊕ Fin m' ≃ Fin n),
        SpecialDaggerFrobeniusMatrix
          (coordMul eqv ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) M)
          (colOf (coordUnit eqv ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) e)) 1 ∧
        star (coordUnit eqv ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) e) ⬝ᵥ
          coordUnit eqv ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) e = n := by
  have rO := stateNeutral_cutResolution (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char) (G := G)
    (Ssym := Ssym) (Kf := Kf) (passageUnitary := passageUnitary) (τ := τ) (N := N) (S := S) (hsa := hsa) (hZ := hZ)
    (hJ := hJ) hS fl hf hL squares cf hcf
  have hpass := stateNeutralSector_extrasCross (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char)
    (D₁ := D₁) (G := G) (hsa := hsa) (hZ := hZ) hcr
  have hspanU := extrasCut_unitSpan G hZ Ssym Kf passageUnitary τ (by kernel_exact hJ) N S hS fl hf
    (stateNeutralObj_homogeneous hsa)
    (stateNeutralObj_karoubi_neutral P words Kc hG char G Ssym hsa)
  have hspanV := extrasCut_fermionSpan G hZ Ssym Kf passageUnitary τ (by kernel_exact hJ) N S hS fl hf hL squares cf hcf
    (stateNeutralObj_homogeneous hsa) (stateNeutralObj_karoubi_neutral P words Kc hG char G Ssym hsa)
  have hμ := stateCut_image_mul_central (P := P) (words := words) (Ssym := Ssym) (Kf := Kf)
    (passageUnitary := passageUnitary) (N := N) (Sel := S) (R := statePaletteReading P words Kc hG char D₁)
    (hR := statePaletteReading_unitDetects P words Kc hG char D₁) (ι₀ := stateNeutralSector P words Kc hG char D₁ G hsa)
    (b := bS) (t := tS) (hpal := stateNeutralMul_central P words Kc hG char G hsa hZ)
    (hs := stateNeutralSector_mulReadA P words Kc hG char D₁ G hsa)
  have hη := stateCut_image_unit_central (P := P) (words := words) (Ssym := Ssym) (Kf := Kf)
    (passageUnitary := passageUnitary) (N := N) (Sel := S) (R := statePaletteReading P words Kc hG char D₁)
    (hR := statePaletteReading_unitDetects P words Kc hG char D₁) (ι₀ := stateNeutralSector P words Kc hG char D₁ G hsa)
    (b := bS) (t := tS) (hpal := stateNeutralUnit_central P words Kc hG char G hsa hZ)
    (hs := stateNeutralSector_unitReadA P words Kc hG char D₁ G hsa)
  have h := stateCut_centralSuperPackage P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
    (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralSector P words Kc hG char D₁ G hsa)
    (stateNeutralSector_graded_left P words Kc hG char D₁ G hK hr hlabel hsa)
    (stateNeutralSector_graded_right P words Kc hG char D₁ G hK hr hlabel hsa)
    (stateNeutralSector_unit_absorb P words Kc hG char D₁ G hK hr hlabel hsa) (bS) (tS)
    (Fintype.card G.Γ) Fintype.card_pos (stateNeutralSector_special P words Kc hG char D₁ G hsa) squares cf hstd
    (stateNeutralSector_comp_adjoint P words Kc hG char D₁ G hsa) (fun _ => rfl) hpass rO hspanU hspanV hμ hη
  exact h

end SymPlGH.Evaluation.Ordinary.Palette
