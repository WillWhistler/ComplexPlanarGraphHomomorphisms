module

public import SymPlGH.Evaluation.Ordinary.Palette.StrandCupCurl
public import SymPlGH.Evaluation.Ordinary.Palette.StructuralCutTransport
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCupClosure
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZLoop

/-!
# The standard COPY cup of the strand at the pointed cut category

Lemmas 17.15, 17.16 and 17.27.

The read strand of the palette with the extras is identified with the strand of the palette, included in the palette
with the extras, by the identity corner followed by the identification of the strand ranges (`stateStrandW`), a
unitary. When the native pairing of the strand letter is the identity, the read COPY cup of the strand is the image of
the native cup of the strand of the palette through this unitary (`statePalette_readCup`). The curl of that native cup
is unitary (`paletteStrandCup_curl_unitary`), so its standard decomposition over the unitary labels of the structural
second opening is carried to the pointed cut category (`structuralCut_cupStandard`): the COPY cup of the strand is
standard at the cut (`stateCut_cupA_standard`), and so is the record COPY cup, identified with it by the inclusions of
the strand (`recordZCut_cupA_standard`).

At the state datum the structural opening and its idempotent completion carry `gradeSplitInst1`–`gradeSplitInst11`,
declared after the instances of the reading cut, as in `StructuralCutTransport` and in the other statements at the
datum, so that their instance terms agree syntactically. The two statements are applications of
`structuralCut_cupStandard`, whose readings at the cut are typed with the instances of the reading cut alone, as are
`stateCutReading` and `recordZReading`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Tensor.Opening
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped Matrix

/-! ## The read COPY cup of the strand in the palette with the extras -/

section Link

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Kronecker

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
attribute [local instance] to_ext_component_additive to_ext_component_linear

attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

set_option quotPrecheck false in
local notation "χs" => stateDatum P words Kc hG char
set_option quotPrecheck false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁
set_option quotPrecheck false in
local notation "sχ" => (toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand
set_option quotPrecheck false in
local notation "cχ" => Kc.inComponent (stateDatum P words Kc hG char) (strandCup Φ)
set_option quotPrecheck false in
local notation "pIχ" => projectionIncl (component₂Dagger (stateDatum P words Kc hG char))
set_option quotPrecheck false in
local notation "Txχ" => toExtComponent (stateDatum P words Kc hG char)

/-- The identification of the strand ranges out of the palette with the extras, onto the read strand. -/
abbrev stateStrandOutR : (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).obj
    ((toExtComponent (stateDatum P words Kc hG char)).obj
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) ⟶
    (statePaletteReading P words Kc hG char D₁).w αA :=
  stateStrandOut P words Kc hG char

/-- The identification of the strand ranges from the read strand into the palette with the extras. -/
abbrev stateStrandInR : (statePaletteReading P words Kc hG char D₁).w αA ⟶
    (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).obj
      ((toExtComponent (stateDatum P words Kc hG char)).obj
        ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) :=
  stateStrandIn P words Kc hG char

/-- The strand range outclusion followed by the inclusion is the identity. -/
theorem stateStrandOutR_comp_inR : stateStrandOutR P words Kc hG char D₁ ≫ stateStrandInR P words Kc hG char D₁ = 𝟙 _ :=
  stateStrandOut_comp_in P words Kc hG char

/-- The strand range inclusion followed by the outclusion is the identity. -/
theorem stateStrandInR_comp_outR : stateStrandInR P words Kc hG char D₁ ≫ stateStrandOutR P words Kc hG char D₁ = 𝟙 _ :=
  stateStrandIn_comp_out P words Kc hG char

/-- The adjoint of the strand range inclusion is the outclusion. -/
theorem stateStrandInR_adjoint : (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint
    (stateStrandInR P words Kc hG char D₁) = stateStrandOutR P words Kc hG char D₁ :=
  stateStrandIn_adjoint P words Kc hG char

/-- The adjoint of the strand range outclusion is the inclusion. -/
theorem stateStrandOutR_adjoint : (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint
    (stateStrandOutR P words Kc hG char D₁) = stateStrandInR P words Kc hG char D₁ :=
  (congrArg (paletteDagger₂ χs).adjoint (stateStrandInR_adjoint P words Kc hG char D₁)).symm.trans
    ((paletteDagger₂ χs).adjoint_adjoint _)

/-- **The strand of the palette included in the palette with the extras, identified with the read strand**: the
identity corner followed by the identification of the strand ranges. -/
abbrev stateStrandW : (paletteInclusion (stateDatum P words Kc hG char)).obj
    ((projectionIncl (Kc.componentDagger (stateDatum P words Kc hG char))).obj
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) ⟶
    (statePaletteReading P words Kc hG char D₁).w αA :=
  (paletteFullIso (stateDatum P words Kc hG char)
    ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)).hom ≫ stateStrandOutR P words Kc hG char D₁

/-- The adjoint of the strand identification is the strand range inclusion followed by the inverse
    full palette isomorphism. -/
theorem stateStrandW_adjoint :
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (stateStrandW P words Kc hG char D₁) =
      stateStrandInR P words Kc hG char D₁ ≫ (paletteFullIso χs sχ).inv :=
  ((paletteDagger₂ χs).adjoint_comp _ _).trans
    (congrArg₂ (· ≫ ·) (stateStrandOutR_adjoint P words Kc hG char D₁) (paletteFullIso_adjoint χs sχ))

/-- The strand identification is an isometry. -/
theorem stateStrandW_isometry : stateStrandW P words Kc hG char D₁ ≫
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (stateStrandW P words Kc hG char D₁) = 𝟙 _ :=
  (congrArg (stateStrandW P words Kc hG char D₁ ≫ ·) (stateStrandW_adjoint P words Kc hG char D₁)).trans
    ((Category.assoc _ _ _).trans ((congrArg ((paletteFullIso χs sχ).hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (paletteFullIso χs sχ).inv) (stateStrandOutR_comp_inR P words Kc hG char D₁)).trans
        (Category.id_comp _)))).trans (paletteFullIso χs sχ).hom_inv_id))

/-- The strand identification is a coisometry. -/
theorem stateStrandW_coisometry : (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint
    (stateStrandW P words Kc hG char D₁) ≫ stateStrandW P words Kc hG char D₁ = 𝟙 _ :=
  (congrArg (· ≫ stateStrandW P words Kc hG char D₁) (stateStrandW_adjoint P words Kc hG char D₁)).trans
    ((Category.assoc _ _ _).trans ((congrArg (stateStrandInR P words Kc hG char D₁ ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ stateStrandOutR P words Kc hG char D₁)
        (paletteFullIso χs sχ).inv_hom_id).trans (Category.id_comp _)))).trans
      (stateStrandInR_comp_outR P words Kc hG char D₁)))

set_option maxHeartbeats 400000 in
/-- **The read COPY cup of the strand in the palette with the extras is the image of the native cup of the
strand of the palette** (Lemma 17.15), through the unitary `stateStrandW`, when the native pairing of the
strand letter is the identity. -/
theorem statePalette_readCup (G : Kc.OpenedGrades (stateDatum P words Kc hG char))
    (hpair : Φ.duals.pair () = Equiv.refl _) :
    readCup (statePaletteReading P words Kc hG char D₁) (stateCupA P words) =
      (ε (paletteInclusion (stateDatum P words Kc hG char)) ≫ (paletteInclusion (stateDatum P words Kc hG char)).map
        (ε (projectionIncl (Kc.componentDagger (stateDatum P words Kc hG char))) ≫
          (projectionIncl (Kc.componentDagger (stateDatum P words Kc hG char))).map
            (Kc.inComponent (stateDatum P words Kc hG char) (strandCup Φ)) ≫
          δ (projectionIncl (Kc.componentDagger (stateDatum P words Kc hG char)))
            ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)
            ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) ≫
        δ (paletteInclusion (stateDatum P words Kc hG char))
          ((projectionIncl (Kc.componentDagger (stateDatum P words Kc hG char))).obj
            ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))
          ((projectionIncl (Kc.componentDagger (stateDatum P words Kc hG char))).obj
            ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))) ≫
        (stateStrandW P words Kc hG char D₁ ⊗ₘ stateStrandW P words Kc hG char D₁) := by
  have hcU : Kc.inComponent χs (strandUnit Φ G.unit_mem) ≫
      (Kc.componentDagger χs).adjoint (componentMulA P words Kc hG char G) = cχ := by
    rw [componentMulA, (Kc.componentDagger χs).adjoint_adjoint, strandCup_eq_copy hpair G.copy_mem G.unit_mem,
      OpenedGrades.inComponent_comp]
  have hT : (Txχ).map (componentUnitA P words Kc hG char G) ≫
      (component₂Dagger χs).adjoint ((Txχ).map (componentMulA P words Kc hG char G)) = (Txχ).map cχ := by
    rw [← toExtComponent_adjoint, ← (Txχ).map_comp]
    exact congrArg (Txχ).map hcU
  have h2 := cup_conj (Φ := pIχ) (B := (statePaletteReading P words Kc hG char D₁).w αA)
    (projectionIncl_daggerTensor (component₂Dagger χs)) (stateStrandInR P words Kc hG char D₁)
    (stateStrandOutR P words Kc hG char D₁) (stateStrandOutR_comp_inR P words Kc hG char D₁)
    (stateStrandInR_adjoint P words Kc hG char D₁) ((Txχ).map (componentUnitA P words Kc hG char G))
    ((Txχ).map (componentMulA P words Kc hG char G)) (unitReadA P words (Rχ)) (mulReadA P words (Rχ))
    (statePalette_unitReadA P words Kc hG char D₁ G) (statePalette_mulReadA P words Kc hG char D₁ G)
  have h3 := paletteInclusion_cup_corner χs sχ cχ
  have h4 : ((paletteFullIso χs sχ).hom ⊗ₘ (paletteFullIso χs sχ).hom) ≫
      (stateStrandOutR P words Kc hG char D₁ ⊗ₘ stateStrandOutR P words Kc hG char D₁) =
      stateStrandW P words Kc hG char D₁ ⊗ₘ stateStrandW P words Kc hG char D₁ :=
    tensorHom_comp_tensorHom _ _ _ _
  exact ((stateCupA_read P words (Rχ)).trans h2).trans
    ((congrArg (fun z => (ε (pIχ) ≫ (pIχ).map z ≫ δ (pIχ) ((Txχ).obj sχ) ((Txχ).obj sχ)) ≫
        (stateStrandOutR P words Kc hG char D₁ ⊗ₘ stateStrandOutR P words Kc hG char D₁)) hT).trans
      ((congrArg (· ≫ (stateStrandOutR P words Kc hG char D₁ ⊗ₘ stateStrandOutR P words Kc hG char D₁))
        h3.symm).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h4))))

/-! ### The standard COPY cups at the pointed cut category -/

open SymPlGH.NeutralReconstruction SymPlGH.CompactOpening.GradeProjectors

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char))

variable [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]
  {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] SymmetryInput.braided SymmetryInput.additive SymmetryInput.linear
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
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  [Ssym.fib.Faithful] {m : G.paletteGrades.Even T' → ℕ} (B : ∀ X, Module.Basis (Fin (m X)) ℂ (Ssym.fib.obj X))
  (fibreAdjoint : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
    physicalMapRead Ssym.fib (B Y) (B X) ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
      (physicalMapRead Ssym.fib (B X) (B Y) f)ᴴ)
  (fibreTensor : ∀ X Y, (tensoratorMatrix Ssym.fib B X Y)ᴴ * tensoratorMatrix Ssym.fib B X Y = 1)
  (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')), (η Ssym.fib v : ℂ) =
    star ((B (𝟙_ (G.paletteGrades.Even T'))).equivFun (ε Ssym.fib (1 : ℂ))) ⬝ᵥ
      (B (𝟙_ (G.paletteGrades.Even T'))).equivFun v)
  (pAdj : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint ((centralImage J').map f) =
      (centralImage J').map ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f))
  (pUnit : (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (ε (centralImage J')) = η (centralImage J'))
  (pTensor : ∀ X Y, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (δ (centralImage J') X Y) =
    μ (centralImage J') X Y)
  (N : CStarNorm (daggerMonoidalOpened (daggerFibreOfUnitaryCoordinates
    (G.paletteGrades.evenDagger T' paletteDagger) (paletteDagger₂ (stateDatum P words Kc hG char))
    (centralImage J') Ssym.fib B fibreAdjoint fibreTensor fibreUnit pAdj pUnit pTensor)
      passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))

set_option quotPrecheck false in
local notation "SRu" => stateCutReading P words (daggerFibreOfUnitaryCoordinates
  (G.paletteGrades.evenDagger T' paletteDagger) (paletteDagger₂ (stateDatum P words Kc hG char))
  (centralImage J') Ssym.fib B fibreAdjoint fibreTensor fibreUnit pAdj pUnit pTensor) passageUnitary N S
  (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)

set_option maxHeartbeats 400000 in
/-- **The COPY cup of the strand is standard at the pointed cut category** (Lemmas 17.15 and 17.16): when the native
pairing of the strand letter is the identity and the curl of the strand letter is unitary, the read COPY cup of
the strand is the image of the native cup of the strand of the palette, of unitary curl, through the unitary
`stateStrandW` (`statePalette_readCup`), and its standard decomposition over the unitary labels of the
structural second opening is carried to the cut (`structuralCut_cupStandard`). -/
theorem stateCut_cupA_standard (hpair : Φ.duals.pair () = Equiv.refl _) (letter : Φ.LetterCurlUnitary)
    (fin : ∀ X Y : Kc.Component (stateDatum P words Kc hG char), FiniteDimensional ℂ (X ⟶ Y))
    (hτu : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
    [hpass : Fact (PreservesSectorPassage (K := paletteInclusion (stateDatum P words Kc hG char))
      (J := G.paletteGrades.evenCenter T') (J' := J') τ)]
    (sq : ∀ X, G.paletteGrades.Homogeneous X 1 → T'.twist.app X ≫ T'.twist.app X = 𝟙 X)
    (hS : StructuralPointedPalette Ssym)
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened (daggerFibreOfUnitaryCoordinates
      (G.paletteGrades.evenDagger T' paletteDagger) (paletteDagger₂ (stateDatum P words Kc hG char))
      (centralImage J') Ssym.fib B fibreAdjoint fibreTensor fibreUnit pAdj pUnit pTensor) passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
        (centralImage J') (paletteInclusion (stateDatum P words Kc hG char)) τ Ssym.fib)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g) :
    CupStandard (orbitCutRegularFibre S squares (SRu)) (stateCupA P words) :=
  structuralCut_cupStandard Ssym paletteDagger B fibreAdjoint fibreTensor fibreUnit (palette_braiding_unitary _)
    (paletteInclusion _) τ _ passageUnitary N (paletteInclusion_daggerTensor _)
    (fun f => structuralMap_map_adjoint Ssym paletteDagger B fibreAdjoint fibreTensor fibreUnit
      (palette_braiding_unitary _) (paletteInclusion _) τ pAdj pUnit pTensor (paletteInclusion_daggerTensor _) hτu
      passageUnitary f)
    (fun P' => Fibres.rangeRowState P' (componentRows _ P'.obj.X))
    (palette_full_finiteDimensional _ fin (G.paletteGrades.evenProperty T'))
    (Fibres.range_unit_scalarSimple (Kc.componentDagger _) (component_unit_scalarSimple _))
    (fun f => Fibres.range_squareBound (componentRows _) fin f) sq hS S hL squares
    (statePaletteReading P words Kc hG char D₁) (statePaletteReading_unitDetects P words Kc hG char D₁)
    (stateCupA P words) _ (paletteStrandCup_curl_unitary Kc _ letter) (stateStrandW P words Kc hG char D₁)
    (stateStrandW_isometry P words Kc hG char D₁) (stateStrandW_coisometry P words Kc hG char D₁)
    (statePalette_readCup P words Kc hG char D₁ G hpair) (SRu) (stateCupA P words) (𝟙 _)
    (cupIdentified_refl (SRu) (stateCupA P words))

end Link

end SymPlGH.Evaluation.Ordinary.Palette
