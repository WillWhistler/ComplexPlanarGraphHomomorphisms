module

public import SymPlGH.Evaluation.Ordinary.Palette.StateTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPin
public import SymPlGH.Evaluation.Ordinary.Palette.StateLineLeft
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePassage

/-!
# The tags of the record at a selected orbit

Theorem 17.23 (on `A` the physical grade is read by a single controlled tensor whose constant is chosen so that
capping by the code counit gives the identity; on crossing a strand from right to left its prescribed
permutation is used; in a table the ambient letter is the pair `A ⊗ A`), Lemmas 17.16, 17.19 and 17.27.

The letter of a typed `X` is its realized pair: the identity of the pair is a generated map from `X` to `A ⊗ A` with a
generated left inverse (`statePair`, `statePairInv`, `statePairInv_mul_statePair`), so every coordinate of `X` steps
its labels (`exists_step_of_pair`). With the left-label form of the field lines of a plain palette of a regular fibre,
every set of grade and centre factors whose grades act on the labels gives a gauge of the tags in which a typed `X`
steps by the chosen transitions `labelStep` (`exists_gaugeTags_of_plain`), when the letters of the tables are the
compiled letters.

For a reading followed by a dagger tensor functor, the pinned grade readers of the strand at the image points, scaled
by a constant, are grade factors of the tags of `A` as soon as their pins, scaled alike, are a complete family of
orthogonal self-adjoint idempotents and the pinned readers have label supports (`gradeTagsA_comp`): the functor
carries the pins to the pinned readers. A label support at the roster cuts of a selected orbit is a label support
over the roster (`orbitRosterPointed_labelSupport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents

section Algebra

/-- A conjugated family adding up to the identity adds up to the identity, when the conjugation is split by the
identity. -/
theorem sum_conj_of_total {Q : Type*} [Category Q] [Preadditive Q] {X Y : Q} {ι : Type*} [Fintype ι]
    (a : X ⟶ Y) (b : Y ⟶ X) (hab : a ≫ b = 𝟙 X) (f : ι → (Y ⟶ Y)) (hf : ∑ i, f i = 𝟙 Y) :
    ∑ i, a ≫ f i ≫ b = 𝟙 X := by
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hf, Category.id_comp, hab]

/-- The images of a family adding up to the identity, conjugated by an isomorphism, add up to the identity. -/
theorem sum_conj_map_of_total {Q Q' : Type*} [Category Q] [Preadditive Q] [Category Q'] [Preadditive Q']
    (F : Q ⥤ Q') [F.Additive] {V : Q} {Y : Q'} (ψ : F.obj V ≅ Y) {ι : Type*} [Fintype ι] (p : ι → (V ⟶ V))
    (hp : ∑ i, p i = 𝟙 V) :
    ∑ i, ψ.inv ≫ F.map (p i) ≫ ψ.hom = 𝟙 Y := by
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← F.map_sum, hp, F.map_id, Category.id_comp,
    ψ.inv_hom_id]

/-- Conjugates by a pair split by the identity multiply as the conjugate of the product. -/
theorem conj_comp_conj {Q : Type*} [Category Q] {X Y : Q} (a : X ⟶ Y) (b : Y ⟶ X) (hba : b ≫ a = 𝟙 Y)
    (f g : Y ⟶ Y) : (a ≫ f ≫ b) ≫ (a ≫ g ≫ b) = a ≫ (f ≫ g) ≫ b := by
  simp only [Category.assoc]
  rw [reassoc_of% hba]

/-- A conjugate of a self-adjoint arrow by an arrow and its adjoint is self-adjoint. -/
theorem adjoint_conj {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] (D : SymPlGH.ComplexDagger Q)
    {X Y : Q} (a : X ⟶ Y) (b : Y ⟶ X) (hab : D.adjoint a = b) (f : Y ⟶ Y) (hf : D.adjoint f = f) :
    D.adjoint (a ≫ f ≫ b) = a ≫ f ≫ b := by
  rw [D.adjoint_comp, D.adjoint_comp, hf, ← hab, D.adjoint_adjoint, Category.assoc]

/-- A nonzero multiple of a conjugated inverse multiple is the conjugate. -/
theorem smul_conj_inv_smul {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] {X Y Y' X' : Q} (a : X ⟶ Y)
    {c : ℂ} (hc : c ≠ 0) (f : Y ⟶ Y') (b : Y' ⟶ X') : c • (a ≫ (c⁻¹ • f) ≫ b) = a ≫ f ≫ b := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Algebra

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter CompiledRoles TypedRecordTables)
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## The realized pair of a typed `X` -/

section Pair

/-- **The identity of the realized pair, from a typed `X` to `A ⊗ A`.** -/
def statePairGen (o : Bool) : (statePalette P words).Gen (.letter (some (CompiledLetter.odd o))) (.tensor αA αA) :=
  ⟨(1 : Mat (lineExtAlph P words).dim (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ()))),
    (lineExtAlph P words).one_mem (.tensor (.letter ()) (.letter ()))⟩

/-- **The identity of the realized pair, from `A ⊗ A` to a typed `X`.** -/
def statePairInvGen (o : Bool) : (statePalette P words).Gen (.tensor αA αA) (.letter (some (CompiledLetter.odd o))) :=
  ⟨(1 : Mat (lineExtAlph P words).dim (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ()))),
    (lineExtAlph P words).one_mem (.tensor (.letter ()) (.letter ()))⟩

/-- **The chart of the realized pair of a typed `X`**, a generated map from `X` to `A ⊗ A`. -/
def statePair (o : Bool) : (statePalette P words).homSpan (.letter (some (CompiledLetter.odd o))) (.tensor αA αA) :=
  ⟨(statePalette P words).read (statePairGen P words o), (statePalette P words).gen_mem _⟩

/-- **The inverse chart of the realized pair of a typed `X`**, a generated map from `A ⊗ A` to `X`. -/
def statePairInv (o : Bool) :
    (statePalette P words).homSpan (.tensor αA αA) (.letter (some (CompiledLetter.odd o))) :=
  ⟨(statePalette P words).read (statePairInvGen P words o), (statePalette P words).gen_mem _⟩

/-- **The inverse chart of the realized pair is a left inverse of the chart.** -/
theorem statePairInv_mul_statePair (o : Bool) : (statePairInv P words o).1 * (statePair P words o).1 = 1 := by
  have hA : stateChartL P words αA * (stateChartL P words αA)ᴴ = 1 := ofEquiv_mul_adj_self _
  have hAA : stateChartL P words (.tensor αA αA) * (stateChartL P words (.tensor αA αA))ᴴ = 1 := by
    change (stateChartL P words αA ⊗ₖ stateChartL P words αA) *
      (stateChartL P words αA ⊗ₖ stateChartL P words αA)ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, Matrix.one_kronecker_one]
  have hgg : (statePairInvGen P words o).1 * (statePairGen P words o).1 =
      (1 : Mat (lineExtAlph P words).dim (rL P words (.letter (some (CompiledLetter.odd o))))
        (rL P words (.letter (some (CompiledLetter.odd o))))) := by
    show (1 : Mat (lineExtAlph P words).dim (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ()))) *
      1 = 1
    exact Matrix.one_mul 1
  change (stateChartL P words (.letter (some (CompiledLetter.odd o))))ᴴ * (statePairInvGen P words o).1 *
      stateChartL P words (.tensor αA αA) * ((stateChartL P words (.tensor αA αA))ᴴ * (statePairGen P words o).1 *
        stateChartL P words (.letter (some (CompiledLetter.odd o)))) = 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stateChartL P words (.tensor αA αA)), hAA, Matrix.one_mul,
    ← Matrix.mul_assoc (statePairInvGen P words o).1, hgg, Matrix.one_mul, stateChartL_isometry]

end Pair

/-! ## The gauge of the tags of a plain palette -/

section Gauge

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  {Pl : PointedLabels d Lab} {D nZ : ℕ}

end Gauge

/-! ## Grade factors of a reading followed by a dagger tensor functor -/

section Comp

universe u₁ v₁ u₂ v₂

variable {Q : Type u₁} [Category.{v₁} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The pin of the grade reader of the strand at an opened point.** -/
abbrev statePinA (t : Fin D) : R.w αA ⟶ R.w αA :=
  pin d (R.G (stateReadA P words) ≫ (R.e (.letter none) αA).hom) (O.pt t)

variable {Q' : Type u₂} [Category.{v₂} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q'] [∀ X Y : Q', FiniteDimensional ℂ (X ⟶ Y)]
  {d' : MonoidalDagger Q'} (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
  (hΦ : DaggerTensorFunctor d d' Φ)
  (faithful : ∀ {X Y : Word (PLetter L.period)} (f : (statePalette P words).homSpan X Y),
    Φ.map (R.G f) = 0 → R.G f = 0)

end Comp

/-! ## Label supports at the pointed cut category -/

section Cut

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
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **A label support at the roster cuts is a label support over the roster** (`orbitRosterPointed`). -/
theorem orbitRosterPointed_labelSupport
    (squares : ∀ {W X : (completedProjectionNorm N).Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    {Y : OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point} {f : Y ⟶ Y} {σ : OrbitRoster S → OrbitRoster S}
    (h : letI := S.finiteLabels
      letI := completedUnitAction (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
        S.labels.unitIso S.labels.tensorIso
      letI := orbitRosterFintype S
      letI := Classical.decEq ((completedOrbitCutLabels (completedProjectionNorm N) S.dagger S.dagger_eq
        S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point).ArrowRoster
          (completedOrbitUnitPointChart (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
            S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point))
      ((orbitPositiveLabels (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
        S.labels.unitIso S.labels.tensorIso S.point squares).pointed).LabelSupport f σ) :
    (orbitRosterPointed S squares).LabelSupport f σ :=
  h

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
