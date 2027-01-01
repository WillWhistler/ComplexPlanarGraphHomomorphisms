module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCentre
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordCut
public import SymPlGH.Literature.CompactOpeningUnitaryPaletteSelectionLabels

/-!
# The selected orbit of the opening of the palette with field lines on states

Lemma 17.16 (the central functor from the zero-grade part). For the palette with field lines on
states, symmetry inputs with unitary coordinates of the even
fibre, a central functor of the plus part with its laws and unitary passages, a monoidal comparison with the
inclusion of palettes, and the inputs of `GradeProjectors.selectEvenCompletedPaletteOfSourceCurl`, the dagger fibre
of the coordinates carries the maximal tensor-contractive C⋆ norm of its opening with a selected orbit of the
completion of its projections (`openingSelection_elim`), together with
* the square roots of positive endomorphisms of the completed projections: those of the maximal completion
  (`fullEvenPaletteOpeningNorm_squares`) pass to the completed projections (`readingCut_projectionSquares`), both
  stated through `CompletedAdjointSquares`;
* the labels of the selected orbit, the completed projections of the images of the structural labels
  (`GradeProjectors.selectEvenCompletedPaletteOfSourceCurl_labels_obj`).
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
open SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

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
attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

section Squares

universe u₀ v₀ u₁ v₁ u₂ v₂

/-- **Every positive endomorphism square of a completion is the square of an endomorphism**: each `f ≫ f†` has
the form `g ≫ g†`. -/
structure CompletedAdjointSquares {C₀ : Type u₀} [Category.{v₀} C₀] [Preadditive C₀] [Linear ℂ C₀]
    {d₀ : ComplexDagger C₀} (N₀ : CStarNorm d₀) : Prop where
  /-- The square root of a positive endomorphism square. -/
  square : ∀ {X Y : N₀.Completed} (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ N₀.dagger.adjoint f = g ≫ N₀.dagger.adjoint g

variable {Q₁ : Type u₁} [Category.{v₁} Q₁] [Preadditive Q₁] [Linear ℂ Q₁] [MonoidalCategory Q₁]
  [MonoidalPreadditive Q₁] [MonoidalLinear ℂ Q₁] {d₁ : MonoidalDagger Q₁}
  {E₁ : Type u₂} [Category.{v₂} E₁] [MonoidalCategory E₁] [BraidedCategory E₁] [Preadditive E₁] [Linear ℂ E₁]
  [RightRigidCategory E₁] {dE₁ : MonoidalDagger E₁}
  {J₁ : E₁ ⥤ Center Q₁} [J₁.Braided] {F₁ : E₁ ⥤ ModuleCat.{0} ℂ} [F₁.LaxBraided]
  (K₁ : DaggerFibre dE₁ d₁ (centralImage J₁) F₁)
  (pU₁ : ∀ (X : E₁) (Y : Q₁), d₁.adjoint (centralPassage J₁ X Y).hom = (centralPassage J₁ X Y).inv)
  (N₁ : CStarNorm (daggerMonoidalOpened K₁ pU₁).toComplexDagger)

/-- **The square roots of positive endomorphisms pass to the completed projections** (for Lemma 17.16): if every
positive endomorphism square `f ≫ f†` of the completion of an opening has the form `g ≫ g†`, so has every one of the
completion of its projections. The instance that the norm is tensor-contractive is a named argument, which may be
stated for another form of the dagger of the opening. -/
theorem readingCut_projectionSquares [_hN₁ : N₁.TensorContractive] (squares : CompletedAdjointSquares N₁)
    {X Y : (completedProjectionNorm N₁).Completed} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N₁).dagger.adjoint f =
      g ≫ (completedProjectionNorm N₁).dagger.adjoint g :=
  completedProjection_adjointSquare_exists N₁ squares.square f

end Squares

section FullSquares

universe u₃ v₃ u₄ v₄ w₃ w₄

open Functor.LaxMonoidal (ε μ) in
open Functor.OplaxMonoidal (η δ) in
/-- **The square roots of positive endomorphisms of the maximal completion of the full palette opening**
(for Lemma 17.16): the maximal C⋆ norm of the unitary-fibre coend of the full palette opening has the square roots of
`maximalOpeningNormOfUnitaryCoordinates_adjointSquare`. -/
theorem fullEvenPaletteOpeningNorm_squares
    {C₃ : Type u₃} [Category.{v₃} C₃] [MonoidalCategory C₃] [BraidedCategory C₃]
    [Preadditive C₃] [Linear ℂ C₃] [MonoidalPreadditive C₃] [MonoidalLinear ℂ C₃]
    [RigidCategory C₃] [IsIdempotentComplete C₃]
    {Γ₃ : Type w₃} [CommGroup Γ₃] [Fintype Γ₃] (G₃ : GradeProjectors C₃ Γ₃) (T₃ : G₃.toStructuralGrading.Balanced)
    {P₃ : Type u₄} [Category.{v₄} P₃] [MonoidalCategory P₃]
    [Preadditive P₃] [Linear ℂ P₃] [MonoidalPreadditive P₃] [MonoidalLinear ℂ P₃]
    (J₃ : G₃.Even T₃ ⥤ Center P₃) [J₃.Braided] [(centralImage J₃).Additive] [(centralImage J₃).Linear ℂ]
    (F₃ : G₃.Even T₃ ⥤ ModuleCat.{0} ℂ) [F₃.Braided] [F₃.Additive] [F₃.Linear ℂ] [F₃.Faithful]
    (sD₃ : MonoidalDagger C₃) (pD₃ : MonoidalDagger P₃)
    {m₃ : G₃.Even T₃ → ℕ} (B₃ : ∀ X, Module.Basis (Fin (m₃ X)) ℂ (F₃.obj X))
    (fA₃ : ∀ {X Y : G₃.Even T₃} (f : X ⟶ Y),
      physicalMapRead F₃ (B₃ Y) (B₃ X) ((sD₃.fullSubcategory (G₃.evenProperty T₃)).adjoint f) =
        (physicalMapRead F₃ (B₃ X) (B₃ Y) f)ᴴ)
    (fT₃ : ∀ X Y, (tensoratorMatrix F₃ B₃ X Y)ᴴ * tensoratorMatrix F₃ B₃ X Y = 1)
    (fU₃ : ∀ v : F₃.obj (𝟙_ (G₃.Even T₃)), (η F₃ v : ℂ) =
      star ((B₃ (𝟙_ (G₃.Even T₃))).equivFun (ε F₃ (1 : ℂ))) ⬝ᵥ (B₃ (𝟙_ (G₃.Even T₃))).equivFun v)
    (pA₃ : ∀ {X Y : G₃.Even T₃} (f : X ⟶ Y), pD₃.adjoint ((centralImage J₃).map f) =
      (centralImage J₃).map ((sD₃.fullSubcategory (G₃.evenProperty T₃)).adjoint f))
    (pU₃ : pD₃.adjoint (ε (centralImage J₃)) = η (centralImage J₃))
    (pT₃ : ∀ X Y, pD₃.adjoint (δ (centralImage J₃) X Y) = μ (centralImage J₃) X Y)
    (pP₃ : ∀ (X : G₃.Even T₃) (Y : P₃), pD₃.adjoint (centralPassage J₃ X Y).hom = (centralPassage J₃ X Y).inv)
    (sB₃ : ∀ {X Y : P₃} (f : X ⟶ Y), ∃ r : ℝ, pD₃.toComplexDagger.SquareBound f r)
    (sR₃ : ∀ X : P₃, pD₃.toComplexDagger.RowState X)
    {L₃ : Type w₄} {γ₃ : L₃ → G₃.Even T₃} (sec₃ : SectorDecomposition γ₃) {j₃ : L₃}
    (uS₃ : γ₃ j₃ ≅ 𝟙_ (G₃.Even T₃)) (sL₃ : ∀ k, 𝟙 (γ₃ k) ≠ 0) :
    CompletedAdjointSquares (GradeProjectors.fullEvenPaletteOpeningNorm G₃ T₃ J₃ F₃ sD₃ pD₃ B₃ fA₃ fT₃ fU₃ pA₃ pU₃
      pT₃ pP₃ sB₃ sR₃ sec₃ uS₃ sL₃) :=
  ⟨fun f => maximalOpeningNormOfUnitaryCoordinates_adjointSquare (sD₃.fullSubcategory (G₃.evenProperty T₃)) pD₃ J₃
    F₃ B₃ fA₃ fT₃ fU₃ pA₃ pU₃ pT₃ pP₃ sB₃ sR₃ sec₃ uS₃ sL₃ f⟩

end FullSquares

section SelectionElim

variable (Kc : @CodeOpeningData (liftAlph L P.hdiag P.frt) (liftTypedFamily L P.hdiag P.scale P.frt)
    (liftFamilyInput P))
  (hG : ∀ A, PassesExtras (Φ := liftTypedFamily L P.hdiag P.scale P.frt) (E := LineExtra P words)
    (t := lineExtraMat P words) ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
    UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)

set_option hygiene false in
/-- The component datum of the palette at the extension by its extras. -/
local notation "χ₁" => stateDatum P words Kc hG char

variable (G : Kc.OpenedGrades χ₁) [RigidCategory (UnitPalette χ₁)] [IsIdempotentComplete (UnitPalette χ₁)]
  {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette χ₁, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy) [Ssym.fib.Faithful]
  (fibreAdjoint : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
    physicalMapRead Ssym.fib (Ssym.basis Y) (Ssym.basis X)
      ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
    (physicalMapRead Ssym.fib (Ssym.basis X) (Ssym.basis Y) f)ᴴ)
  (fibreTensor : ∀ X Y, (tensoratorMatrix Ssym.fib Ssym.basis X Y)ᴴ * tensoratorMatrix Ssym.fib Ssym.basis X Y = 1)
  (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')),
    (Functor.OplaxMonoidal.η Ssym.fib v : ℂ) =
      star ((Ssym.basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε Ssym.fib (1 : ℂ))) ⬝ᵥ
        (Ssym.basis (𝟙_ _)).equivFun v)
  {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ χ₁)} [J'.Braided]
  [(centralImage J').Additive] [(centralImage J').Linear ℂ]
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ χ₁),
    (paletteDagger₂ χ₁).adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙ paletteInclusion χ₁)
  [NatTrans.IsMonoidal τ.hom]
  (hA : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
    (paletteDagger₂ χ₁).adjoint ((centralImage J').map f) =
      (centralImage J').map ((paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')).adjoint f))
  (hU : (paletteDagger₂ χ₁).adjoint (Functor.LaxMonoidal.ε (centralImage J')) =
    Functor.OplaxMonoidal.η (centralImage J'))
  (hT : ∀ A B, (paletteDagger₂ χ₁).adjoint (Functor.OplaxMonoidal.δ (centralImage J') A B) =
    Functor.LaxMonoidal.μ (centralImage J') A B)

set_option maxHeartbeats 800000 in
/-- **The completed opening of the palette with the extras, with its selected orbit** (Lemma 17.16):
for the palette with field lines on states, symmetry inputs with unitary coordinates of the even fibre,
a central functor of the plus part with its laws and unitary passages, and the inputs of
`GradeProjectors.selectEvenCompletedPaletteOfSourceCurl`, the dagger fibre of the coordinates carries a
tensor-contractive C⋆ norm with a selected orbit of the completion of its projections, the square roots of positive
endomorphisms of the completed projections, and labels the images of the structural labels. -/
theorem openingSelection_elim
    (sourceRows : ∀ X : UnitPalette₂ χ₁, (paletteDagger₂ χ₁).toComplexDagger.RowState X)
    {Lσ : Type} {γ : Lσ → G.paletteGrades.Even T'} (sectors : SectorDecomposition γ) {j : Lσ}
    (unitSector : γ j ≅ 𝟙_ (G.paletteGrades.Even T')) (sectorLive : ∀ k, 𝟙 (γ k) ≠ 0)
    (passage : PreservesSectorPassage (K := paletteInclusion χ₁) (J := G.paletteGrades.evenCenter T') (J' := J') τ)
    (sq : ∀ X : UnitPalette χ₁, G.paletteGrades.Homogeneous X 1 → T'.twist.app X ≫ T'.twist.app X = 𝟙 X)
    (support : ∀ g, ∃ X : UnitPalette χ₁, G.paletteGrades.Homogeneous X g ∧ 𝟙 X ≠ 0)
    (structuralUnit : ScalarSimple (𝟙_ (UnitPalette χ₁)))
    (finite : ∀ X Y : G.paletteGrades.Even T', FiniteDimensional ℂ (X ⟶ Y))
    (structuralRows : ∀ X : UnitPalette χ₁, (paletteDagger (χ := χ₁)).toComplexDagger.RowState X)
    (structuralBounds : ∀ {X Y : UnitPalette χ₁} (f : X ⟶ Y),
      ∃ r : ℝ, (paletteDagger (χ := χ₁)).toComplexDagger.SquareBound f r)
    (unitaryBraid : ∀ X Y : UnitPalette χ₁, (paletteDagger (χ := χ₁)).adjoint (β_ X Y).hom = (β_ X Y).inv)
    (cover : ∀ W : UnitPalette₂ χ₁, ∃ (X : UnitPalette χ₁) (i : W ⟶ (paletteInclusion χ₁).obj X)
      (p : (paletteInclusion χ₁).obj X ⟶ W), i ≫ p = 𝟙 W)
    (canonical : ∀ X : UnitPalette χ₁, G.paletteGrades.Homogeneous X 1 →
      T'.twist.app X = rightTensorCurl (η_ X (Xᘁ)) ((paletteDagger (χ := χ₁)).adjoint (η_ X (Xᘁ))) (β_ X X).hom)
    (unitLive : 𝟙 (𝟙_ (UnitPalette₂ χ₁)) ≠ 0)
    {p : Prop}
    (k : ∀ (N : CStarNorm (daggerMonoidalOpened (daggerFibreOfUnitaryCoordinates
          (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')) (paletteDagger₂ χ₁) (centralImage J')
          Ssym.fib Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT) passageUnitary).toComplexDagger)
      [N.TensorContractive]
      (S : CompletedOrbitSelection (completedProjectionNorm N)
        (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)))),
      (∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
        ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
          g ≫ (completedProjectionNorm N).dagger.adjoint g) →
      (∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened (daggerFibreOfUnitaryCoordinates
          (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')) (paletteDagger₂ χ₁) (centralImage J')
          Ssym.fib Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT) passageUnitary) N).obj
        ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
          (centralImage J') (paletteInclusion χ₁) τ Ssym.fib)).obj x.obj)) → p) :
    p := by
  -- the norm and the selection are elaborated once, by their own instances, and reused
  have hN := GradeProjectors.fullEvenPaletteOpeningNorm_tensorContractive G.paletteGrades T' J' Ssym.fib
    paletteDagger (paletteDagger₂ χ₁) Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT passageUnitary
    (palette₂_squareBound χ₁) sourceRows sectors unitSector sectorLive
  have sqN := fullEvenPaletteOpeningNorm_squares G.paletteGrades T' J' Ssym.fib paletteDagger (paletteDagger₂ χ₁)
    Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT passageUnitary (palette₂_squareBound χ₁) sourceRows
    sectors unitSector sectorLive
  let S := GradeProjectors.selectEvenCompletedPaletteOfSourceCurl G.paletteGrades T' J' Ssym.fib paletteDagger
    (paletteDagger₂ χ₁) Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT passageUnitary
    (palette₂_squareBound χ₁) sourceRows sectors unitSector sectorLive (paletteInclusion χ₁) τ passage monodromy
    sq support structuralUnit finite structuralRows structuralBounds unitaryBraid cover canonical unitLive
  refine @k _ hN S
    (fun f => readingCut_projectionSquares (daggerFibreOfUnitaryCoordinates
        (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')) (paletteDagger₂ χ₁) (centralImage J')
        Ssym.fib Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT) passageUnitary _ (_hN₁ := hN) sqN f)
    fun x => ?_
  exact (GradeProjectors.selectEvenCompletedPaletteOfSourceCurl_labels_obj G.paletteGrades T' J' Ssym.fib
    paletteDagger (paletteDagger₂ χ₁) Ssym.basis fibreAdjoint fibreTensor fibreUnit hA hU hT passageUnitary
    (palette₂_squareBound χ₁) sourceRows sectors unitSector sectorLive (paletteInclusion χ₁) τ passage monodromy
    sq support structuralUnit finite structuralRows structuralBounds unitaryBraid cover canonical unitLive x).trans
    (GradeProjectors.functorValue_congr rfl (GradeProjectors.functorValue_congr rfl rfl))

end SelectionElim

end SymPlGH.Evaluation.Ordinary.Palette
