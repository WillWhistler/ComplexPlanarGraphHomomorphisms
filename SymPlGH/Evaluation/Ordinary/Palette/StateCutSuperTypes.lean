module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutSuperInputs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperClosed
public import SymPlGH.Util.InlineProofs

/-!
# Inputs from super points at a fermion of the pointed cut category by the type of the graded blocks

Lemma 17.27 (types M and Q), Lemmas 17.19 and 17.16. At super points of the read strand at a fermion
of the cut with the pin of the vacuum, the passages
through the crossings and the scale of the vacuum pin, the graded blocks of the coordinate superalgebra are of type M
or of type Q (`SuperPoints.of_blockTypes`), so a proposition that holds in both types holds
(`StateCutSuperInputs.of_blockTypes`).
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
/-- **The hypotheses of `StateCutSuperInputs.of_blockTypes`**: at every braiding of the fermion and super points
as in `StateCutSuperInputs`, the pin data of the super points and the proposition in both types of graded blocks. -/
def StateCutSuperTypesHyp
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) {X : C} (ι₀ : X ⟶ R.w αA) (s : ℂ) (Concl : Prop) : Prop :=
  ∀ (Bf : FermionBraiding (OCd) cf.obj cf.square) (m m' : ℕ)
      (U : Fin m → (𝟙_ _ ⟶ (SRK).w αA)) (V : Fin m' → (cf.obj ⟶ (SRK).w αA))
      (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ)
      (hP : SuperPoints (OCd) cf.square ((OCd).adjoint ((paletteOrbitCut Kf passageUnitary N S).map ι₀) ≫
        (paletteOrbitCut Kf passageUnitary N S).map ι₀) U V (mulReadA P words (SRK)) (unitReadA P words (SRK)) M e),
      PointsPass (SRK) U →
      (∀ (b : PLetter L.period) (j : Fin m'), (SRK).OddPointPasses Bf.toHalfBraiding (V j)
        ((SRK).G (stateLetterCross P words (some CompiledLetter.even) b))) →
      ∀ (n : ℕ) (eqv : Fin m ⊕ Fin m' ≃ Fin n)
        (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
        (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n),
      ((∀ g : 𝟙_ _ ⟶ cf.obj, g = 0) ∧ (OCd).adjoint cf.square.hom = cf.square.inv ∧
        𝟙 (𝟙_ (OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
          S.labels.unitIso S.labels.tensorIso S.point)) ≠ 0 ∧
        ∃ c₀ : ℂ, (SRK).diag (recordGenMapX P words 0) vacPinDiag = c₀ • superProj (OCd) U V ∧
          star c₀ = c₀ ∧ SuperCrossFlips U V (strandCrossRead (SRK)) ∧ pzScale P * c₀ ^ 20 = s * star s) ∧
      (∀ (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) (B : ℕ), 0 < B → (∀ l, Zb.k l = B ^ 2) → Concl) ∧
      (∀ (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) (B : ℕ), 0 < B → (∀ l, Zb.k l = 2 * B ^ 2) → Concl)

/-- **Super points by the type of the graded blocks give the proposition of `StateCutSuperInputs`**
(Lemma 17.19): at every braiding of the fermion and super points as in `StateCutSuperInputs`, the fermion has no
points, its square is unitary, the unit is nonzero, the vacuum pin reads as a self-adjoint multiple `c₀` of the
projection onto the super points, which flip at the crossings, with `pzScale c₀²⁰ = s s*`, and the proposition holds
when the graded blocks have dimension `B²` and when they have dimension `2 B²`. -/
theorem StateCutSuperInputs.of_blockTypes
    {squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g}
    {cf : CutFermion S squares} {X : C} {ι₀ : X ⟶ R.w αA} {s : ℂ} {Concl : Prop} (hs : s ≠ 0)
    (h : StateCutSuperTypesHyp P words Kf passageUnitary N S R hR squares cf ι₀ s Concl) :
    StateCutSuperInputs P words Kf passageUnitary N S R hR squares cf ι₀ s Concl := by
  intro Bf m m' U V M e hP hpU hpV n eqv laws hn
  have H := h Bf m m' U V M e hP hpU hpV n eqv laws hn
  exact (FinSuperStarAlgebra.nonempty_evenBlocks (hP.coordAlgebra eqv s laws hn)).elim fun Zb =>
    H.1.2.2.2.elim fun c₀ hq =>
    SuperPoints.of_blockTypes _ hP eqv hs laws hn H.1.1 H.1.2.1 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 H.1.2.2.1 Zb
      (H.2.1 Zb) (H.2.2 Zb)

end SymPlGH.Evaluation.Ordinary.Palette
