module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutReadingEq
public import SymPlGH.Evaluation.Symmetric.FermionCutSuperLaws

/-!
# The laws of super points at the fermionic cut, for a reading of the palette at the cut

Lemmas 17.16 and 17.19. For any reading of the palette at the pointed cut category, super points on
the fermion resolving a
projection, with an associative, unital, Frobenius read product graded by the projection and special with the scale
`√c`, and a standard read COPY cup graded by the projection, have rescaled coordinates `√c M`, `e/√c` forming a special
dagger Frobenius matrix algebra whose unit has squared norm the number of points (`stateCut_superLaws_of_reading`).
The special law is taken through the unit: `a • f` is `f` after the unit scalar `a` (`unitScalar_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **A scalar acts through the unit**: `a • f` is `f` after the unit scalar `a` whiskered onto the source. -/
theorem unitScalar_comp {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {X Y : Q} (a : ℂ) (f : X ⟶ Y) :
    (λ_ X).inv ≫ ((a • 𝟙 (𝟙_ Q)) ▷ X) ≫ (λ_ X).hom ≫ f = a • f := by
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Iso.inv_hom_id_assoc]

section SelCut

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

set_option quotPrecheck false in
local notation "OCd" => orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point

set_option quotPrecheck false in
local notation "SRK" => stateCutReading P words Kf passageUnitary N Sel R hR

set_option quotPrecheck false in
local notation "pOC" => paletteOrbitCut Kf passageUnitary N Sel

variable {V : Pc} (ι₀ : V ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
  (hl : ((paletteDagger.adjoint ι₀ ≫ ι₀) ▷ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) ≫
      mulReadA P words R ≫ (paletteDagger.adjoint ι₀ ≫ ι₀) =
    ((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫ mulReadA P words R)
  (hr : (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
      mulReadA P words R ≫ (paletteDagger.adjoint ι₀ ≫ ι₀) =
    ((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫ mulReadA P words R)
  (hη : unitReadA P words R ≫ paletteDagger.adjoint ι₀ ≫ ι₀ = unitReadA P words R)

set_option quotPrecheck false in
local notation "Rc" => paletteCutReading Kf passageUnitary N Sel R hR


/-- **The laws and the unit norm of super points at the fermionic cut, for a reading of the palette at the cut**
(Lemmas 17.16 and 17.19): super points on the fermion resolving `Pr`, with the read product
associative, unital, Frobenius, graded by `Pr` and special with the scale `√c` (the special law written through the
unit), and a read COPY cup standard in the regular fibre and graded by `Pr`, have rescaled coordinates `√c M`, `e/√c`
forming a special dagger Frobenius matrix algebra whose unit has squared norm the number of points. -/
theorem stateCut_superLaws_of_reading (c : ℕ) (hc : 0 < c)
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion Sel squares) (Lf : LeftFermion cf.move)
    (Rg : GeneratedReading (OCd) (statePalette P words)) {Pr : (Rg).w αA ⟶ (Rg).w αA}
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre Sel squares (Rg)) (stateCupA P words))
    {m m' : ℕ} {U : Fin m → (𝟙_ _ ⟶ (Rg).w αA)} {V : Fin m' → (cf.obj ⟶ (Rg).w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (OCd) cf.square Pr U V (mulReadA P words (Rg)) (unitReadA P words (Rg)) M e)
    (hassoc : (mulReadA P words (Rg) ▷ (Rg).w αA) ≫ mulReadA P words (Rg) =
      (α_ _ _ _).hom ≫ ((Rg).w αA ◁ mulReadA P words (Rg)) ≫ mulReadA P words (Rg))
    (hunitL : (unitReadA P words (Rg) ▷ (Rg).w αA) ≫ mulReadA P words (Rg) = (λ_ _).hom)
    (hunitR : ((Rg).w αA ◁ unitReadA P words (Rg)) ≫ mulReadA P words (Rg) = (ρ_ _).hom)
    (hfrob : ((Rg).w αA ◁ (OCd).adjoint (mulReadA P words (Rg))) ≫ (α_ _ _ _).inv ≫
      (mulReadA P words (Rg) ▷ (Rg).w αA) = mulReadA P words (Rg) ≫ (OCd).adjoint (mulReadA P words (Rg)))
    (hgr : (Pr ▷ (Rg).w αA) ≫ mulReadA P words (Rg) ≫ Pr = (Pr ⊗ₘ Pr) ≫ mulReadA P words (Rg))
    (hread : readCup (Rg) (stateCupA P words) = unitReadA P words (Rg) ≫ (OCd).adjoint (mulReadA P words (Rg)))
    (hgrc : readCup (Rg) (stateCupA P words) ≫ (Pr ▷ (Rg).w αA) =
      readCup (Rg) (stateCupA P words) ≫ ((Rg).w αA ◁ Pr))
    (hco : (λ_ ((Rg).w αA)).inv ≫ (((((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) *
        star ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ)) • 𝟙 (𝟙_ _)) ▷ (Rg).w αA) ≫ (λ_ ((Rg).w αA)).hom ≫
      ((OCd).adjoint ((Pr ⊗ₘ Pr) ≫ mulReadA P words (Rg)) ≫ ((Pr ⊗ₘ Pr) ≫ mulReadA P words (Rg))) = Pr) :
    SpecialDaggerFrobeniusMatrix (coordMul finSumFinEquiv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) M)
        (colOf (coordUnit finSumFinEquiv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) e)) 1 ∧
      star (coordUnit finSumFinEquiv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) e) ⬝ᵥ
        coordUnit finSumFinEquiv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) e = ((m + m' : ℕ) : ℂ) := by
  have hs : ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hc)).ne'
  have h := cutFermion_laws_norm Sel cf Lf (Rg) (stateCupA P words) hstd hP hassoc hunitL hunitR hfrob hgr hread hgrc
    finSumFinEquiv hs ((unitScalar_comp _ _).symm.trans hco)
  exact h

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
