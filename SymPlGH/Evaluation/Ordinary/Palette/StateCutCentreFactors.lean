module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreUnits
public import SymPlGH.Evaluation.Symmetric.OrbitRosterDuals

/-!
# Centre factors of the tags of `A` at the pointed cut category of a structural palette

See Lemmas 17.19, 17.27 and 17.16.

The reading at the pointed cut category is the palette reading followed by the functor to the cut, so its product and
unit of the strand are the images of those of the palette reading through the tensor comparisons of the functor
(`stateCut_mulReadA`, `stateCut_unitReadA`). A family of endomorphisms grading a product is carried to a family grading
the image product by a lax monoidal functor (`gradedMul_map_of`), so the images of the scaled pins grade the product
at the cut when the scaled pins grade it in the palette (`stateCut_gradedMulR_of_pins`), and the unit stays neutral
(`stateCut_unitNeutral_of_pin`). The roster labels have duals on both sides (`orbitRosterPointed_hasDual`), so with
inverse grades the centre factors of the tags of `A` exist at the cut (`stateCut_centreTags`, from
`exists_centreTagsA_of_dual`): products of left and right projections of the neutral algebra, which exist with their
properties (`stateCut_centrePairs`, from `exists_centrePairsA_of_dual`).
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
open scoped Matrix Kronecker

universe u v

/-- **A family grading a product is carried by a lax monoidal functor** to a family grading the product read through
the tensor comparison, every structure of the two categories found by unification. -/
theorem gradedMul_map_of {Q₁ : Type u} {c₁ : Category.{v} Q₁} {m₁ : MonoidalCategory Q₁} {Q₂ : Type*}
    {c₂ : Category Q₂} {m₂ : MonoidalCategory Q₂} (Φ : Q₁ ⥤ Q₂) {hΦ : Φ.LaxMonoidal} {A : Q₁} (μ₁ : A ⊗ A ⟶ A)
    (μ₂ : Φ.obj A ⊗ Φ.obj A ⟶ Φ.obj A) (hμ : μ₂ = Functor.LaxMonoidal.μ Φ A A ≫ Φ.map μ₁) {D : ℕ}
    (x : Fin D → (A ⟶ A)) (mulIdx : Fin D → Fin D → Fin D)
    (h : ∀ a b, (x a ⊗ₘ x b) ≫ μ₁ ≫ x (mulIdx a b) = (x a ⊗ₘ x b) ≫ μ₁) (a b : Fin D) :
    (Φ.map (x a) ⊗ₘ Φ.map (x b)) ≫ μ₂ ≫ Φ.map (x (mulIdx a b)) = (Φ.map (x a) ⊗ₘ Φ.map (x b)) ≫ μ₂ := by
  subst hμ
  calc (Φ.map (x a) ⊗ₘ Φ.map (x b)) ≫ (Functor.LaxMonoidal.μ Φ A A ≫ Φ.map μ₁) ≫ Φ.map (x (mulIdx a b)) =
      Functor.LaxMonoidal.μ Φ A A ≫ Φ.map ((x a ⊗ₘ x b) ≫ μ₁ ≫ x (mulIdx a b)) := by
        rw [Category.assoc, Functor.LaxMonoidal.μ_natural_assoc, Φ.map_comp, Φ.map_comp]
    _ = Functor.LaxMonoidal.μ Φ A A ≫ Φ.map ((x a ⊗ₘ x b) ≫ μ₁) := by rw [h a b]
    _ = (Φ.map (x a) ⊗ₘ Φ.map (x b)) ≫ Functor.LaxMonoidal.μ Φ A A ≫ Φ.map μ₁ := by
        rw [Φ.map_comp, Functor.LaxMonoidal.μ_natural_assoc]

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## Centre factors at the pointed cut category of a structural palette -/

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
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **The product of the strand at the pointed cut category** is the image of the product in the palette through the
tensor comparison of the functor to the cut. -/
theorem stateCut_mulReadA :
    mulReadA P words (stateCutReading P words Kf passageUnitary N Sel R hR) =
      Functor.LaxMonoidal.μ (paletteOrbitCut Kf passageUnitary N Sel) (R.w αA) (R.w αA) ≫
        (paletteOrbitCut Kf passageUnitary N Sel).map (mulReadA P words R) :=
  (Category.assoc (Functor.LaxMonoidal.μ (paletteOrbitCut Kf passageUnitary N Sel) (R.w αA) (R.w αA))
    ((paletteOrbitCut Kf passageUnitary N Sel).map (R.e αA αA).inv)
    ((paletteOrbitCut Kf passageUnitary N Sel).map (R.G (stateMulA P words)))).trans
    (congrArg (Functor.LaxMonoidal.μ (paletteOrbitCut Kf passageUnitary N Sel) (R.w αA) (R.w αA) ≫ ·)
      ((paletteOrbitCut Kf passageUnitary N Sel).map_comp (R.e αA αA).inv (R.G (stateMulA P words))).symm)

/-- **The unit of the strand at the pointed cut category** is the image of the unit in the palette through the unit
comparison of the functor to the cut. -/
theorem stateCut_unitReadA :
    unitReadA P words (stateCutReading P words Kf passageUnitary N Sel R hR) =
      Functor.LaxMonoidal.ε (paletteOrbitCut Kf passageUnitary N Sel) ≫
        (paletteOrbitCut Kf passageUnitary N Sel).map (unitReadA P words R) :=
  (Category.assoc (Functor.LaxMonoidal.ε (paletteOrbitCut Kf passageUnitary N Sel))
    ((paletteOrbitCut Kf passageUnitary N Sel).map R.e₀.inv)
    ((paletteOrbitCut Kf passageUnitary N Sel).map (R.G (stateUnitA P words)))).trans
    (congrArg (Functor.LaxMonoidal.ε (paletteOrbitCut Kf passageUnitary N Sel) ≫ ·)
      ((paletteOrbitCut Kf passageUnitary N Sel).map_comp R.e₀.inv (R.G (stateUnitA P words))).symm)

/-- **The images of the scaled pins at the pointed cut category grade the product of the strand** when the scaled pins
grade it in the palette. -/
theorem stateCut_gradedMulR_of_pins (c : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    (hmul : GradedMulR P words R (fun t => c • statePinA P words R O t) mulIdx) :
    GradedMulR P words (stateCutReading P words Kf passageUnitary N Sel R hR)
      (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c) mulIdx :=
  gradedMul_map_of (paletteOrbitCut Kf passageUnitary N Sel) (mulReadA P words R) _
    (stateCut_mulReadA P words Ssym Kf passageUnitary N Sel R hR) (fun t => c • statePinA P words R O t) mulIdx hmul

/-- **The unit of the strand at the pointed cut category is neutral** when it is neutral in the palette for the scaled
pin of the neutral point. -/
theorem stateCut_unitNeutral_of_pin (c : ℂ) {t₀ : Fin D}
    (hunit : unitReadA P words R ≫ (c • statePinA P words R O t₀) = unitReadA P words R) :
    unitReadA P words (stateCutReading P words Kf passageUnitary N Sel R hR) ≫
        stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c t₀ =
      unitReadA P words (stateCutReading P words Kf passageUnitary N Sel R hR) :=
  (congrArg (· ≫ stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c t₀)
    (stateCut_unitReadA P words Ssym Kf passageUnitary N Sel R hR)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (Functor.LaxMonoidal.ε (paletteOrbitCut Kf passageUnitary N Sel) ≫ ·)
        (((paletteOrbitCut Kf passageUnitary N Sel).map_comp (unitReadA P words R)
          (c • statePinA P words R O t₀)).symm.trans
            (congrArg (paletteOrbitCut Kf passageUnitary N Sel).map hunit))).trans
        (stateCut_unitReadA P words Ssym Kf passageUnitary N Sel R hR).symm))

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
