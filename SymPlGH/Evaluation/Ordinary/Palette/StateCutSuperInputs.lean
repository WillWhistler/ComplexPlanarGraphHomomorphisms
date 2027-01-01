module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralFermionSuper
public import SymPlGH.Util.InlineProofs

/-!
# Inputs from super points of the read strand at a fermion of the pointed cut category

See Section 17. For a reading of the palette with field
lines on states whose nonzero read maps generate the unit, read in the pointed cut category of a selected orbit, a
fermion `f` of the cut and a map `ι` into the read strand, `StateCutSuperInputs` states that a proposition holds at
every braiding of `f` and all even and odd super points of the read strand resolving the range projection `ι^* ι`,
passing the read crossings (the odd ones with the braiding of `f`), whose rescaled coordinates `s M`, `e/s` form a
special dagger Frobenius matrix algebra whose unit has squared norm the dimension. `StateCutSuperPointsExist` states
that such points exist at a fermion with the object of `f`; they then give the proposition
(`StateCutSuperPointsExist.elim`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open Matrix SymPlGH.Algebra.SuperStar
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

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

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)

local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
set_option quotPrecheck false in
local notation "SRK" => stateCutReading P words Kf passageUnitary N S R hR

with_proofs_inline
/-- **Super points of the read strand at a fermion of the cut give a proposition** (Section 17): `Concl`
holds at every braiding `Bf` of the fermion `cf` and all even points `U` and odd points `V` of the read strand at the
cut that are super points resolving `ι^* ι` for the read product and unit, the even ones passing the read crossings
literally and the odd ones with `Bf`, whose rescaled coordinates `s M` and `e/s` form a special dagger Frobenius matrix
algebra whose unit has squared norm the dimension `n`. -/
def StateCutSuperInputs
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) {X : C} (ι₀ : X ⟶ R.w αA) (s : ℂ) (Concl : Prop) : Prop :=
  ∀ (Bf : FermionBraiding (OCd) cf.obj cf.square) (m m' : ℕ)
    (U : Fin m → (𝟙_ _ ⟶ (SRK).w αA)) (V : Fin m' → (cf.obj ⟶ (SRK).w αA))
    (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
    SuperPoints (OCd) cf.square ((OCd).adjoint ((paletteOrbitCut Kf passageUnitary N S).map ι₀) ≫
      (paletteOrbitCut Kf passageUnitary N S).map ι₀) U V (mulReadA P words (SRK)) (unitReadA P words (SRK)) M e →
    PointsPass (SRK) U →
    (∀ (b : PLetter L.period) (j : Fin m'), (SRK).OddPointPasses Bf.toHalfBraiding (V j)
      ((SRK).G (stateLetterCross P words (some CompiledLetter.even) b))) →
    ∀ (n : ℕ) (eqv : Fin m ⊕ Fin m' ≃ Fin n),
    SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1 →
    star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n →
    Concl

/-- **Super points of the read strand at a fermion with the object of a given cut fermion** (Section 17): a
fermion `cf'` of the cut with the object of `cf`, a braiding `Bf` of it, and even and odd points of the read strand at
the cut that are super points resolving `ι^* ι` for the read product and unit, the even ones passing the read crossings
literally and the odd ones with `Bf`, whose rescaled coordinates `s M` and `e/s` form a special dagger Frobenius matrix
algebra whose unit has squared norm the dimension. -/
def StateCutSuperPointsExist
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) {X : C} (ι₀ : X ⟶ R.w αA) (s : ℂ) : Prop :=
  ∃ (cf' : CutFermion S squares) (_ : cf'.obj = cf.obj) (Bf : FermionBraiding (OCd) cf'.obj cf'.square) (m m' : ℕ)
    (U : Fin m → (𝟙_ _ ⟶ (SRK).w αA)) (V : Fin m' → (cf'.obj ⟶ (SRK).w αA))
    (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
    SuperPoints (OCd) cf'.square ((OCd).adjoint ((paletteOrbitCut Kf passageUnitary N S).map ι₀) ≫
      (paletteOrbitCut Kf passageUnitary N S).map ι₀) U V (mulReadA P words (SRK)) (unitReadA P words (SRK)) M e ∧
    PointsPass (SRK) U ∧
    (∀ (b : PLetter L.period) (j : Fin m'), (SRK).OddPointPasses Bf.toHalfBraiding (V j)
      ((SRK).G (stateLetterCross P words (some CompiledLetter.even) b))) ∧
    ∃ (n : ℕ) (eqv : Fin m ⊕ Fin m' ≃ Fin n),
      SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1 ∧
      star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n

/-- **Super points give the proposition of `StateCutSuperInputs`** at every fermion with the object of `cf`. -/
theorem StateCutSuperPointsExist.elim
    {squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g}
    {cf : CutFermion S squares} {X : C} {ι₀ : X ⟶ R.w αA} {s : ℂ} {Concl : Prop}
    (h : StateCutSuperPointsExist P words Kf passageUnitary N S R hR squares cf ι₀ s)
    (hQ : ∀ cf' : CutFermion S squares, cf'.obj = cf.obj →
      StateCutSuperInputs P words Kf passageUnitary N S R hR squares cf' ι₀ s Concl) : Concl := by
  obtain ⟨cf', hobj, Bf, m, m', U, V, M, e, hP, hpU, hpV, n, eqv, laws, hn⟩ := h
  exact hQ cf' hobj Bf m m' U V M e hP hpU hpV n eqv laws hn

/-- **The proposition given by super points is monotone** in the proposition. -/
theorem StateCutSuperInputs.mono
    {squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g}
    {cf : CutFermion S squares} {X : C} {ι₀ : X ⟶ R.w αA} {s : ℂ} {Concl Concl' : Prop} (h : Concl → Concl')
    (hc : StateCutSuperInputs P words Kf passageUnitary N S R hR squares cf ι₀ s Concl) :
    StateCutSuperInputs P words Kf passageUnitary N S R hR squares cf ι₀ s Concl' :=
  fun Bf m m' U V M e hP hpU hpV n eqv laws hn => h (hc Bf m m' U V M e hP hpU hpV n eqv laws hn)

end SymPlGH.Evaluation.Ordinary.Palette
