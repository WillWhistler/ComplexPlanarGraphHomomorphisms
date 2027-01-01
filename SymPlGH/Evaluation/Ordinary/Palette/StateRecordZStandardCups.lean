module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupMoves
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupTransfer
public import SymPlGH.Evaluation.Ordinary.Palette.StatePairCupNest
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZCups
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutStandardCup

/-!
# The standard cups of the letter bends of the record palette

Lemma 17.16 (the native cup is standard on every simple arrow copy, and on tensor words by composing the
pairings), Theorem 17.23 (to draw the cup with a class input and outputs `X^∨ X`, the nested pair cup
`∑_{b,D}(b,D,D,b)` is inserted first), Lemma 17.7.

The pure bend of the whole pair of an odd letter is the nested COPY cup of the strand followed by the identifications
of the pair `A ⊗ A` with the dual odd letter and with the odd letter followed by the empty word (`statePairCup_eq`),
which are unitary. So in every regular fibre in which the COPY cup of the strand is standard, the pure bend is
standard (`statePairCup_standard`): nested standard cups are standard (`CupStandard.cupNest`) and unitaries on the
legs keep cups standard (`CupStandard.unitary_comp`). The record reading identifies the record COPY cup with the COPY
cup of the strand by the inclusions of the strand (`recordZ_cupIdentified`), and the record cup of an odd letter with
the pure bend by the inclusions of its factors (`recordZ_cupIdentifiedX`). So both are standard in the regular fibre
of the record reading as soon as the COPY cup of the strand is standard in that of the reading
(`recordZ_cupA_standard`, `recordZ_cupX_standard`, `CupStandard.of_cupIdentified`). On the words of the table, the cups
of the letter bends of the record palette are these cups carried along the identifications of the words
(`CupStandard.of_heq`): the cup of an odd letter is the record cup of the letter (`recordZ_bendCup_odd_standard`), and
the cup of `A` is the record COPY cup followed by the inverse right unitor on its second factor
(`recordZ_bendCup_even_standard`). So the cup of every letter but the lines is standard where the COPY cup of the strand
is (`recordZ_bendCup_standard`), in particular in the regular fibre over the roster at the pointed cut category
(`recordZCut_bendCup_standard_of`), where at the state datum the COPY cup of the strand is standard
(`stateCut_cupA_standard`, `recordZCut_bendCup_standard`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix

/-- **A standard cup carried along an identification of its word is standard.** -/
theorem CupStandard.of_heq {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    {R : RegularFibre F Lab} {X Y X' Y' : Word L} {ω : F.homSpan .empty (.tensor X Y)} (h : CupStandard R ω)
    (ω' : F.homSpan .empty (.tensor X' Y')) (e : Word.tensor X Y = Word.tensor X' Y') (hω : HEq ω'.1 ω.1) :
    CupStandard R ω' := by
  obtain ⟨rfl, rfl⟩ := Word.tensor.inj e
  have hω' : ω' = ω := Subtype.ext (eq_of_heq hω)
  rw [hω']
  exact h

/-- A matrix carried along an identification of its target word is heterogeneously equal to it. -/
theorem heq_cast_word {L : Type} {d : L → ℕ} {W W' : Word L} (e : W = W') (X : Mat d .empty W) :
    HEq (e ▸ X : Mat d .empty W') X := by
  subst e
  rfl

/-- The right unitor of a word, as a generated map. -/
abbrev spanUnitR {L : Type} {F : Alphabet L} (X : Word L) : F.homSpan (.tensor X .empty) X :=
  ⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period)) [NeZero L.period]

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The pure bend of the whole pair of an odd letter is standard where the COPY cup of the strand
is** (Lemmas 17.16 and 17.27): it is the nested COPY cup of the strand followed by unitaries on its
legs (`statePairCup_eq`). -/
theorem statePairCup_standard {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    {Rf : RegularFibre (statePalette P words) Lab}
    (hA : CupStandard Rf (stateCupA P words)) (o : Bool) : CupStandard Rf (statePairCup P words o) := by
  rw [statePairCup_eq P words o]
  exact (CupStandard.cupNest hA hA).unitary_comp _ _ (statePairToDual_unitary P words o).1
    (statePairToDual_unitary P words o).2 (statePairToUnitR_unitary P words o).1 (statePairToUnitR_unitary P words o).2

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (Z : ZChart P words) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))

/-- **The record COPY cup is standard where the COPY cup of the strand is** Lemma 17.16 and Theorem 17.23: the record
reading identifies it with the COPY cup of the strand by the inclusions of the strand (`recordZ_cupIdentified`). -/
theorem recordZ_cupA_standard (hA : CupStandard (R.regularFibre Pl) (stateCupA P words)) :
    CupStandard ((recordZReading Z R).regularFibre Pl) (recordZCupA Z) :=
  CupStandard.of_cupIdentified Pl R (recordZReading Z R) (stateCupA P words) (recordZCupA Z)
    (recordZStrandIncl Z R) (recordZStrandIncl Z R) (recordZ_cupIdentified Z R) hA

/-- **The record cup of an odd letter is standard where the pure bend is** Lemma 17.16 and Theorem 17.23: the record
reading identifies it with the pure bend by the inclusions of its factors (`recordZ_cupIdentifiedX`). -/
theorem recordZ_cupX_standard (o : Bool) (hX : CupStandard (R.regularFibre Pl) (statePairCup P words o)) :
    CupStandard ((recordZReading Z R).regularFibre Pl) (recordZCupX Z o) :=
  CupStandard.of_cupIdentified Pl R (recordZReading Z R) (statePairCup P words o) (recordZCupX Z o)
    (recordZDualIncl Z R o) (recordZOddIncl Z R o) (recordZ_cupIdentifiedX Z R o) hX

end Reading

section Bends

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecord.TypedRecordTables Lp}
  (ρ : TypedRecord.CompiledRoles T L.period W) (σ' : Fin T.letters → CompiledLetter L.period)
  (hσ : ∀ x, σ' (ρ.letter x) = x) (Z : ZChart P words) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  {Rf : RegularFibre (recordZPalette P words Z) Lab}

/-- **The cup of an odd letter in the letter bends of the record palette is standard where the record cup of the
letter is** (Lemma 17.27): on the word of the table it is that cup (`recordZLetterBends_cupF_odd_eq`). -/
theorem recordZ_bendCup_odd_standard (o : Bool) (hX : CupStandard Rf (recordZCupX Z o)) :
    CupStandard Rf
      ⟨(recordZLetterBends ρ σ' hσ Z).cupF (.odd o), ((recordZLetterBends ρ σ' hσ Z).cupF_real (.odd o)).mem⟩ :=
  CupStandard.of_heq hX _ (stateLetterCupWord_eq ρ σ' hσ (.odd o))
    ((heq_of_eq (recordZLetterBends_cupF_odd_eq ρ σ' hσ Z o)).trans
      (heq_cast_word (d := (statePalette P words).dim) (stateLetterCupWord_eq ρ σ' hσ (.odd o))
        ((recordZCupX Z o).1 :
          Mat (statePalette P words).dim .empty (roleWord [CompiledLetter.dualL (.odd o), .odd o]))))

/-- **The cup of `A` in the letter bends of the record palette is standard where the record COPY cup
is** (Lemma 17.27): on the word of the table it is the record COPY cup followed by the inverse right
unitor on its second factor
(`recordZLetterBends_cupF_even`), a unitary. -/
theorem recordZ_bendCup_even_standard (hA : CupStandard Rf (recordZCupA Z)) :
    CupStandard Rf
      ⟨(recordZLetterBends ρ σ' hσ Z).cupF .even, ((recordZLetterBends ρ σ' hσ Z).cupF_real .even).mem⟩ := by
  have hρ : (ofEquiv (Equiv.prodUnique (Index (recordZPalette P words Z).dim αA) Unit)) *
      (ofEquiv (Equiv.prodUnique (Index (recordZPalette P words Z).dim αA) Unit))ᴴ = 1 := by
    rw [ofEquiv_adj, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]
  have hρ' : (ofEquiv (Equiv.prodUnique (Index (recordZPalette P words Z).dim αA) Unit))ᴴ *
      ofEquiv (Equiv.prodUnique (Index (recordZPalette P words Z).dim αA) Unit) = 1 := by
    rw [ofEquiv_adj, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]
  have hU := hA.unitary_comp (spanId αA) (spanAdj (spanUnitR αA))
    (by simp only [Matrix.conjTranspose_one, Matrix.one_mul]) (by simp only [Matrix.conjTranspose_one, Matrix.one_mul])
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hρ)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hρ')
  exact CupStandard.of_heq hU _ (stateLetterCupWord_eq ρ σ' hσ .even)
    ((heq_of_eq (recordZLetterBends_cupF_even ρ σ' hσ Z)).trans
      (heq_cast_word (d := (statePalette P words).dim) (stateLetterCupWord_eq ρ σ' hσ .even)
        (((1 : Mat (statePalette P words).dim αA αA) ⊗ₖ
          (ofEquiv (Equiv.prodUnique (Index (statePalette P words).dim αA) Unit))ᴴ) *
            @id (Mat (statePalette P words).dim .empty (.tensor αA αA)) (recordZCupA Z).1 :
            Mat (statePalette P words).dim .empty (roleWord [CompiledLetter.dualL .even, .even]))))

end Bends

section Letters

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecord.TypedRecordTables Lp}
  (ρ : TypedRecord.CompiledRoles T L.period W) (σ' : Fin T.letters → CompiledLetter L.period)
  (hσ : ∀ x, σ' (ρ.letter x) = x) (Z : ZChart P words)
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))

/-- **The cups of the letter bends of the record palette are standard where the COPY cup of the strand is**, on every
letter but the lines Lemma 17.16 and Theorem 17.23: the cup of `A` through the record COPY cup
(`recordZ_cupA_standard`, `recordZ_bendCup_even_standard`), the cup of an odd letter through the pure bend of its
pair (`statePairCup_standard`, `recordZ_cupX_standard`, `recordZ_bendCup_odd_standard`). -/
theorem recordZ_bendCup_standard (hA : CupStandard (R.regularFibre Pl) (stateCupA P words)) :
    ∀ x : CompiledLetter L.period, (∀ r b, x ≠ .line r b) →
      CupStandard ((recordZReading Z R).regularFibre Pl)
        ⟨(recordZLetterBends ρ σ' hσ Z).cupF x, ((recordZLetterBends ρ σ' hσ Z).cupF_real x).mem⟩
  | .even, _ => recordZ_bendCup_even_standard P words ρ σ' hσ Z (recordZ_cupA_standard P words Pl Z R hA)
  | .odd o, _ => recordZ_bendCup_odd_standard P words ρ σ' hσ Z o
      (recordZ_cupX_standard P words Pl Z R o (statePairCup_standard P words hA o))
  | .line r b, hx => absurd rfl (hx r b)

end Letters

section Cut

open SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Tensor.Opening
open SymPlGH.Evaluation.Structural

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {Tb : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, Tb.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G Tb monodromy)

variable {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even Tb ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even Tb)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even Tb) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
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

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecord.TypedRecordTables Lp}
  (ρ : TypedRecord.CompiledRoles T L.period W) (σ' : Fin T.letters → CompiledLetter L.period)
  (hσ : ∀ x, σ' (ρ.letter x) = x) (Z : ZChart P words)

end Cut

section Datum

open SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Tensor.Opening
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Kronecker

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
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


variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {Tr : TypedRecord.TypedRecordTables Lp}
  (ρ : TypedRecord.CompiledRoles Tr L.period W) (σ' : Fin Tr.letters → CompiledLetter L.period)
  (hσ : ∀ x, σ' (ρ.letter x) = x) (Z : ZChart P words)

end Datum

end SymPlGH.Evaluation.Ordinary.Palette
