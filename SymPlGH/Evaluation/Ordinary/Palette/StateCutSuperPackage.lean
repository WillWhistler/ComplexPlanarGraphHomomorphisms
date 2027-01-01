module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutSuperLaws
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutSectorGraded
public import SymPlGH.Evaluation.Symmetric.FermionSectorSpecialCut

/-!
# Super points at the fermionic cut from a sector of the palette, with their laws

Lemmas 17.16 and 17.19. For a sector `ι₀` of the strand of the palette with field lines on states
absorbing either factor of the
read product, fixing the read unit and satisfying the special law with the scale `c`, the range projection of the image
of `ι₀` on the read strand at the cut (`stateCutRangeProj`) grades the read product and the read COPY cup and satisfies
the special law with the scale `√c · √c̄`. So super points of the read strand resolving it have rescaled coordinates
`√c M`, `e/√c` forming a special dagger Frobenius matrix algebra whose unit has squared norm the dimension, when the
read COPY cup is standard at the cut (`stateCut_superPackage`).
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


set_option quotPrecheck false in
local notation "Πc" => ((OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀)

/-- **The range projection of the image of a sector**, on the read strand at the cut. -/
def stateCutRangeProj : (Rc).w αA ⟶ (Rc).w αA := (OCd).adjoint ((pOC).map ι₀) ≫ (pOC).map ι₀

set_option quotPrecheck false in
local notation "Πs" => stateCutRangeProj P words Ssym Kf passageUnitary N Sel R hR ι₀

/-- **The special law of the image of a sector at the cut, with the scale `√c · √c̄`**, in the product of the
reading at the cut. -/
theorem stateCut_special_of_sector (c : ℕ)
    (hco₀ : (c : ℂ) • (paletteDagger.adjoint (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
        mulReadA P words R) ≫ (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
        mulReadA P words R)) = paletteDagger.adjoint ι₀ ≫ ι₀) :
    (((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) * star ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ)) •
      ((OCd).adjoint ((Πc ⊗ₘ Πc) ≫ (Rc).pointMul (stateMulA P words)) ≫
        ((Πc ⊗ₘ Πc) ≫ (Rc).pointMul (stateMulA P words))) = Πc :=
  (congrArg (fun t : ℂ => t • ((OCd).adjoint ((Πc ⊗ₘ Πc) ≫ (Rc).pointMul (stateMulA P words)) ≫
      ((Πc ⊗ₘ Πc) ≫ (Rc).pointMul (stateMulA P words)))) (sqrt_natCast_mul_star c)).trans
    (paletteCut_special_law Kf passageUnitary N Sel R hR (stateMulA P words) ι₀ _ hco₀)

include hl in
/-- **The read product at the cut is graded by the range projection of the image of a sector.** -/
theorem stateCutRangeProj_graded :
    (Πs ▷ (Rc).w αA) ≫ mulReadA P words (Rc) ≫ Πs = (Πs ⊗ₘ Πs) ≫ mulReadA P words (Rc) :=
  stateCut_sector_graded_left P words Ssym Kf passageUnitary N Sel R hR ι₀ hl

include hl hr hη in
/-- **The read COPY cup at the cut is graded by the range projection of the image of a sector.** -/
theorem stateCutRangeProj_cupA_graded :
    readCup (Rc) (stateCupA P words) ≫ (Πs ▷ (Rc).w αA) =
      readCup (Rc) (stateCupA P words) ≫ ((Rc).w αA ◁ Πs) :=
  stateCut_cupA_graded_of_sector P words Ssym Kf passageUnitary N Sel R hR ι₀ hl hr hη

/-- **The special law of the read product at the cut on the range of the image of a sector**, written through the
unit, from the special law with the scale `c` of the sector of the palette, with the scale `√c · √c̄`. -/
theorem stateCutRangeProj_special (c : ℕ)
    (hco₀ : (c : ℂ) • (paletteDagger.adjoint (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
        mulReadA P words R) ≫ (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
        mulReadA P words R)) = paletteDagger.adjoint ι₀ ≫ ι₀) :
    (λ_ ((Rc).w αA)).inv ≫ (((((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) *
        star ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ)) • 𝟙 (𝟙_ _)) ▷ (Rc).w αA) ≫ (λ_ ((Rc).w αA)).hom ≫
      ((OCd).adjoint ((Πs ⊗ₘ Πs) ≫ mulReadA P words (Rc)) ≫ ((Πs ⊗ₘ Πs) ≫ mulReadA P words (Rc))) = Πs :=
  have h := (unitScalar_comp _ _).trans
    (stateCut_special_of_sector P words Ssym Kf passageUnitary N Sel R hR ι₀ c hco₀)
  h

include hl hr hη in
/-- **The laws and the unit norm of super points at the fermionic cut resolving the image of a
sector** (Lemmas 17.16 and 17.19): the rescaled coordinates `√c M`, `e/√c` form a special dagger
Frobenius matrix algebra whose
unit has squared norm the number of points, when the read COPY cup is standard at the cut. -/
theorem stateCut_superLaws (c : ℕ) (hc : 0 < c)
    (hco₀ : (c : ℂ) • (paletteDagger.adjoint (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
        mulReadA P words R) ≫ (((paletteDagger.adjoint ι₀ ≫ ι₀) ⊗ₘ (paletteDagger.adjoint ι₀ ≫ ι₀)) ≫
        mulReadA P words R)) = paletteDagger.adjoint ι₀ ≫ ι₀)
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion Sel squares) (Lf : LeftFermion cf.move)
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre Sel squares (Rc)) (stateCupA P words))
    {m m' : ℕ} {U : Fin m → (𝟙_ _ ⟶ (Rc).w αA)} {V : Fin m' → (cf.obj ⟶ (Rc).w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (OCd) cf.square Πs U V (mulReadA P words (Rc)) (unitReadA P words (Rc)) M e) :
    SpecialDaggerFrobeniusMatrix (coordMul finSumFinEquiv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) M)
        (colOf (coordUnit finSumFinEquiv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) e)) 1 ∧
      star (coordUnit finSumFinEquiv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) e) ⬝ᵥ
        coordUnit finSumFinEquiv ((Real.sqrt ((c : ℕ) : ℝ) : ℝ) : ℂ) e = ((m + m' : ℕ) : ℂ) := by
  have h := stateCut_superLaws_of_reading P words Ssym Kf passageUnitary N Sel c hc squares cf Lf (Rc) hstd hP
    (mulReadA_assoc P words (Rc)) (unitReadA_mul P words (Rc)) (mulReadA_unit P words (Rc))
    (mulReadA_frobenius P words (Rc)) (stateCutRangeProj_graded P words Ssym Kf passageUnitary N Sel R hR ι₀ hl)
    (stateCupA_read P words (Rc))
    (stateCutRangeProj_cupA_graded P words Ssym Kf passageUnitary N Sel R hR ι₀ hl hr hη)
    (stateCutRangeProj_special P words Ssym Kf passageUnitary N Sel R hR ι₀ c hco₀)
  exact h

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
