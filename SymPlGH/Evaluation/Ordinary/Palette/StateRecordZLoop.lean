module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZ
public import SymPlGH.Evaluation.Symmetric.ReadingRangeMaps
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutLoopWeights
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLoopBar

/-!
# The loop of the COPY cup of the strand in the record palette at refined tags

See Lemmas 17.19, 17.27 and 17.16.

* The COPY cup of the strand, the unit of the strand followed by the adjoint of its product, is a generator of the
  record palette at refined tags (`recordZCupA`), ray-realized with constant one (`recordZCupA_rReal`).
* In a reading through a typed realization in a self-adjoint projection completion, the cup state of a map, followed by
  the inclusions of the ranges of its two factors, is the cup state of its read compression
  (`ofRealizationIn_cupState`). On the strand the record chart is the identity, so the range of the strand is the
  whole strand (`readProj_strand`), its inclusion is unitary (`recordZStrandIncl`), and it carries the cup state of the
  record COPY cup to the cup state of the COPY cup of the strand (`recordZ_cupState`, `recordZ_cupIdentified`).
* The loop weights of plain palette data on a regular fibre are the weights of the inner labels of the cup
  (`loopWeight_toLabelled`).
* So at a selected orbit of the completion, under the hypotheses of `stateCut_cupWeight_average_of` on the grade
  factors, the weights of the inner labels of the record COPY cup and the loop weights of every plain palette of the
  regular fibre of the record reading average every function of the left unit point over the roster with the factor
  `D z` (`recordZCut_cupWeight_average_of`, `recordZCut_loopWeight_of`): the hypothesis `hwt` of
  `loopAverage_of_labels`. Its hypothesis `hdep` is `cut_rval_through_points` at the record reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Tensor.Opening SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd (TypedRealization)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal loopWeight rval)
open scoped Matrix Kronecker

/-! ## The cup state through a typed realization -/

section Realization

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} {L₁ M₁ : Type} {A₁ : Alphabet L₁} {B₁ : Alphabet M₁}
  (T : TypedRealization A₁ B₁) (real : T.ExpandsGenerated) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) B₁)

/-- **The unit comparison of the ranges** is that of the empty word followed by the projection (stated without a
finite-dimensionality hypothesis). -/
alias ofRealizationIn_e₀_inv_eq := SymPlGH.Evaluation.Symmetric.GeneratedReading.ofRealizationIn_e₀_inv

/-- **The cup state of a map read in the ranges**, followed by the inclusions of the ranges of its two factors, is the
cup state of its read compression between the realized words. -/
theorem ofRealizationIn_cupState {X Y : Word L₁} (f : A₁.homSpan .empty (.tensor X Y)) :
    ((R.ofRealizationIn T real).e₀.inv ≫ (R.ofRealizationIn T real).G f ≫
        ((R.ofRealizationIn T real).e X Y).hom) ≫ (R.rangeIncl T real X ⊗ₘ R.rangeIncl T real Y) =
      R.e₀.inv ≫ R.readExpand T real f ≫ (R.eRealize T X Y).hom := by
  rw [ofRealizationIn_e₀_inv_eq T real R, R.ofRealizationIn_G_eq T real, R.ofRealizationIn_e_hom T real]
  simp only [Category.assoc]
  erw [Category.assoc]
  have hE : (R.eRealize T X Y).hom ≫ (R.readProj T X ⊗ₘ R.readProj T Y) =
      R.readProj T (.tensor X Y) ≫ (R.eRealize T X Y).hom := (R.readProj_e T X Y).symm
  rw [tensorHom_comp_tensorHom, R.rangeOut_incl T real X, R.rangeOut_incl T real Y, hE,
    reassoc_of% (R.rangeOut_incl T real (.tensor X Y)), reassoc_of% (R.readExpand_proj T real f)]
  erw [reassoc_of% (R.rangeOut_incl T real .empty), reassoc_of% (R.readProj_expand T real f)]
  rw [reassoc_of% (R.readExpand_proj T real f)]
  rfl

end Realization

/-! ## The COPY cup of the strand in the record palette -/

section Record

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable (P words) in
/-- **The COPY cup of the strand as a diagram of the enlarged record palette**: the unit of the strand followed by the
adjoint of its product. -/
def recordZCupADiag (Pz : (statePalette P words).homSpan αA αA) :
    Diagram (recordPaletteX P words Pz).Gen .empty (.tensor αA αA) :=
  .comp (.gen .unitA) (.adjoint (.gen .mulA))

/-- **The COPY cup of the strand in the record palette at refined tags** (Lemma 17.19, the loop of V): the generator
given by the COPY cup of the enlarged record palette. -/
def recordZCupA (Z : ZChart P words) : (recordZPalette P words Z).homSpan .empty (.tensor αA αA) :=
  ⟨(recordZPalette P words Z).read' (.gen (recordZCupADiag P words Z.proj)), (recordZPalette P words Z).read_mem _⟩

/-- **The record COPY cup is ray-realized**, with constant one. -/
theorem recordZCupA_rReal (Z : ZChart P words) : RReal (F := recordZPalette P words Z) (recordZCupA Z).1 :=
  RReal.of_diagram _

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} (Z : ZChart P words)
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))

/-- **The range of the strand is the whole strand**: on a compiled letter the record chart is the identity. -/
theorem readProj_strand : R.readProj (stateZRealization P words Z) αA = 𝟙 _ := by
  refine (R.G_congr ?_).trans (R.G_one αA)
  change (1 : Matrix (Fin (stateDim P (some CompiledLetter.even))) (Fin (stateDim P (some CompiledLetter.even))) ℂ) *
    (1 : Matrix (Fin (stateDim P (some CompiledLetter.even))) (Fin (stateDim P (some CompiledLetter.even))) ℂ)ᴴ = 1
  rw [Matrix.conjTranspose_one, Matrix.mul_one]

/-- **The inclusion of the strand of the record reading** into the strand of the reading. -/
abbrev recordZStrandIncl : (recordZReading Z R).w αA ⟶ R.w αA :=
  R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) αA

/-- The strand inclusion at refined tags is an isometry. -/
theorem recordZStrandIncl_isometry :
    recordZStrandIncl Z R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (recordZStrandIncl Z R) = 𝟙 _ :=
  (congrArg (recordZStrandIncl Z R ≫ ·)
    (R.adjoint_rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) αA)).trans
      (R.rangeIncl_out (stateZRealization P words Z) (stateZRealization_expands Z) αA)

/-- The strand inclusion at refined tags is a coisometry. -/
theorem recordZStrandIncl_coisometry :
    (DaggerKaroubi.monoidalDagger d).adjoint (recordZStrandIncl Z R) ≫ recordZStrandIncl Z R = 𝟙 _ :=
  (congrArg (· ≫ recordZStrandIncl Z R)
    (R.adjoint_rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) αA)).trans
      ((R.rangeOut_incl (stateZRealization P words Z) (stateZRealization_expands Z) αA).trans (readProj_strand Z R))

/-- The range of the tensor word of two strands is the whole tensor word. -/
theorem readProj_strand_tensor : R.readProj (stateZRealization P words Z) (.tensor αA αA) = 𝟙 _ := by
  refine (R.G_congr ?_).trans (R.G_one _)
  change ((1 : Matrix (Fin (stateDim P (some CompiledLetter.even))) (Fin (stateDim P (some CompiledLetter.even))) ℂ) ⊗ₖ
      (1 : Matrix (Fin (stateDim P (some CompiledLetter.even))) (Fin (stateDim P (some CompiledLetter.even))) ℂ)) *
    ((1 : Matrix (Fin (stateDim P (some CompiledLetter.even))) (Fin (stateDim P (some CompiledLetter.even))) ℂ) ⊗ₖ
      (1 : Matrix (Fin (stateDim P (some CompiledLetter.even))) (Fin (stateDim P (some CompiledLetter.even))) ℂ))ᴴ = 1
  rw [Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.mul_one]

/-- **The inclusions of the strand carry the cup state of the record COPY cup to that of the COPY cup of the
strand.** -/
theorem recordZ_cupState :
    ((recordZReading Z R).e₀.inv ≫ (recordZReading Z R).G (recordZCupA Z) ≫ ((recordZReading Z R).e αA αA).hom) ≫
        (recordZStrandIncl Z R ⊗ₘ recordZStrandIncl Z R) =
      R.e₀.inv ≫ R.G (stateCupA P words) ≫ (R.e αA αA).hom := by
  have h2 := R.readExpand_compress (stateZRealization P words Z) (stateZRealization_expands Z)
    (subMap _ _ _ (recordZCupA Z)) (stateCupA P words) rfl
  have h3 := R.readProj_empty (stateZRealization P words Z)
  have h4 := readProj_strand_tensor Z R
  refine (ofRealizationIn_cupState (stateZRealization P words Z) (stateZRealization_expands Z) R
    (subMap _ _ _ (recordZCupA Z))).trans ?_
  refine congrArg (fun k => R.e₀.inv ≫ k ≫ (R.e αA αA).hom) (h2.trans ?_)
  exact (congrArg₂ (fun a b => a ≫ R.G (stateCupA P words) ≫ b) h3 h4).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- **The record COPY cup is identified with the COPY cup of the strand** by the inclusions of the strand. -/
theorem recordZ_cupIdentified :
    CupIdentified R (recordZReading Z R) (stateCupA P words) (recordZCupA Z) (recordZStrandIncl Z R)
      (recordZStrandIncl Z R) :=
  ⟨recordZStrandIncl_isometry Z R, recordZStrandIncl_coisometry Z R, recordZStrandIncl_isometry Z R,
    recordZStrandIncl_coisometry Z R, recordZ_cupState Z R⟩

end Reading

end Record

/-! ## The loop weights of the plain palette data are the weights of the inner labels -/

section Bridge

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels d Lab) {ι₁ : Type} {F₁ : Alphabet (Option ι₁)}
  (R₁ : GeneratedReading d F₁) {line neutral evenSort : Option ι₁ → Prop}
  {reader : ∀ W : Word (Option ι₁), Set (Mat F₁.dim W W)}
  (PP : PlainPalette (R₁.regularFibre Pl) line neutral evenSort reader)

end Bridge

/-! ## At a selected orbit of the completion -/

section Cut

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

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

set_option quotPrecheck false in
local notation "SR" => stateCutReading P words Kf passageUnitary N Sel R hR
set_option quotPrecheck false in
local notation "dC" => orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point
set_option quotPrecheck false in
local notation "actC" => completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
variable (Z : ZChart P words)

set_option quotPrecheck false in
local notation "RZ" => (recordZReading Z (stateCutReading P words Kf passageUnitary N Sel R hR) :
  GeneratedReading (dC) (recordZPalette P words Z))

/-- **The weights of the inner labels of the record COPY cup at a selected orbit average over the roster**
(Lemmas 17.19 and 17.26): under the hypotheses of `stateCut_cupWeight_average_of` on the grade factors, the weighted
sum of every function of the left unit point is `D z` times its average over the roster. -/
theorem recordZCut_cupWeight_average_of
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (c z : ℂ) {shift : Fin D → OrbitRoster Sel → OrbitRoster Sel}
    (HG : haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      GradeTagsA P words (SR) (orbitRosterPointed Sel squares)
        (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c) shift)
    (τ : Fin D → Ab) (hτ : Function.Bijective τ)
    (hshift : ∀ t a, shift t a = (letI := Sel.finiteLabels; letI := (actC); rosterShift Sel (τ t) a))
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (stateCupA P words)) ≫
      ((R.e αA αA).hom ≫ ((c • statePinA P words R O t) ▷ R.w αA) ≫ (R.e αA αA).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (stateCupA P words)) = z • 𝟙 _)
    (x : OrbitRoster Sel) (f : OrbitPoint Sel → ℂ) :
    haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    ∑ b, cupWeight (d := dC) (orbitRosterPointed Sel squares) (RZ) (recordZCupA Z) x b *
        f (rosterLeftPoint Sel b) =
      ((Fintype.card (Fin D) : ℂ) * z) * ((Fintype.card (OrbitRoster Sel) : ℂ)⁻¹ * ∑ b, f (rosterLeftPoint Sel b)) :=
  stateCut_cupWeight_average_of P words Ssym Kf passageUnitary N Sel R hR O squares c z HG τ hτ hshift hpal (RZ)
    (recordZCupA Z) (recordZStrandIncl Z (SR)) (recordZStrandIncl Z (SR)) (recordZ_cupIdentified Z (SR)) x f

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
