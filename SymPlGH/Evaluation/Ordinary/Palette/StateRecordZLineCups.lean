module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZStandardCups
public import SymPlGH.Evaluation.Ordinary.Palette.StateLineCups
public import SymPlGH.Decision.Spaces.Pair.UnitaryMatrices

/-!
# The standard cups of the lines of the record palette, and of every letter

Lemma 17.8 (`R_w` is an actual unitary from the unit onto `L_wbar ⊗ L_w`, and `L_w` is invertible),
Theorem 17.23 (the restricted cups are unitary, so `tau` is a permutation of `J_0`), Lemma 17.16 (the native cup is
standard on every simple arrow copy).

A cup `ω : 1 → X ⊗ Y` whose matrix is unitary is standard in every regular fibre in which the label counts of `Y ⊗ X`
are those of the unit (`CupStandard.of_unitary_counts`): the label-count matrices of `X` and `Y` are then mutually
inverse, so they are permutation matrices and at every pair of labels the two fibres are both empty or both
one-dimensional, the latter exactly at the middle label of the one-dimensional fibre of the cup, where the component
is the entry of the cup vector, of norm one (`cupVec_norm_one`). The cup of a line of the record palette is unitary: it
is the line cup of the palette, which reads as one (`stateLineCup_adj_mul`, `stateLineCup_mul_adj`), followed by the
inverse right unitor and the associator (`recordLineCup_unitary`). The cup of the dual line gives the label counts of
the reversed pair. So the cups of the lines in the letter bends of the record palette at refined tags are standard in
every regular fibre (`recordZ_bendCup_line_standard`), and with the other letters (`recordZ_bendCup_standard`) the cup
of every letter is standard where the COPY cup of the strand is (`recordZ_bendCup_standard_all`), in particular at the
pointed cut category (`recordZCut_bendCup_standard_all_of`) and at the state datum
(`recordZCut_bendCup_standard_all`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Matrix

/-- An isometry preserves the norms of vectors. -/
theorem star_dotProduct_isometry {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ)
    (hA : Aᴴ * A = 1) (v : n → ℂ) : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

/-- A diagram carried along an equality of its target words reads as a unitary when it does. -/
theorem read'_cast_unitary {L : Type} {F : Alphabet L} {X Y Y' : Word L} (e : Y = Y') (D : Diagram F.Gen X Y)
    (h : (F.read' D)ᴴ * F.read' D = 1 ∧ F.read' D * (F.read' D)ᴴ = 1) :
    (F.read' (e ▸ D))ᴴ * F.read' (e ▸ D) = 1 ∧ F.read' (e ▸ D) * (F.read' (e ▸ D))ᴴ = 1 := by
  subst e
  exact h

/-- The associator reads as a unitary. -/
theorem read'_assoc_unitary {L : Type} (F : Alphabet L) (X Y Z : Word L) :
    (F.read' (.assoc X Y Z))ᴴ * F.read' (.assoc X Y Z) = 1 ∧ F.read' (.assoc X Y Z) * (F.read' (.assoc X Y Z))ᴴ = 1 :=
  RegularFermionFibre.ofEquiv_unitary _

/-- The right unitor reads as a unitary. -/
theorem read'_unitR_unitary {L : Type} (F : Alphabet L) (X : Word L) :
    (F.read' (.unitR X))ᴴ * F.read' (.unitR X) = 1 ∧ F.read' (.unitR X) * (F.read' (.unitR X))ᴴ = 1 :=
  RegularFermionFibre.ofEquiv_unitary _

/-- The adjoint of a diagram reading as a unitary reads as a unitary. -/
theorem read'_adjoint_unitary {L : Type} {F : Alphabet L} {X Y : Word L} (D : Diagram F.Gen X Y)
    (h : (F.read' D)ᴴ * F.read' D = 1 ∧ F.read' D * (F.read' D)ᴴ = 1) :
    (F.read' (.adjoint D))ᴴ * F.read' (.adjoint D) = 1 ∧ F.read' (.adjoint D) * (F.read' (.adjoint D))ᴴ = 1 := by
  show ((F.read' D)ᴴ)ᴴ * (F.read' D)ᴴ = 1 ∧ (F.read' D)ᴴ * ((F.read' D)ᴴ)ᴴ = 1
  exact SymPlGH.Decision.Spaces.Pair.unitary_conjTranspose h

/-- A composite of diagrams reading as unitaries reads as a unitary. -/
theorem read'_comp_unitary {L : Type} {F : Alphabet L} {X Y Z : Word L} (g : Diagram F.Gen X Y)
    (h : Diagram F.Gen Y Z) (hg : (F.read' g)ᴴ * F.read' g = 1 ∧ F.read' g * (F.read' g)ᴴ = 1)
    (hh : (F.read' h)ᴴ * F.read' h = 1 ∧ F.read' h * (F.read' h)ᴴ = 1) :
    (F.read' (.comp g h))ᴴ * F.read' (.comp g h) = 1 ∧ F.read' (.comp g h) * (F.read' (.comp g h))ᴴ = 1 :=
  SymPlGH.Decision.Spaces.Pair.unitary_mul hh hg

section Counts

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- **The vector of a unitary cup has norm one.** -/
theorem cupVec_norm_one {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (h₁ : ω.1ᴴ * ω.1 = 1)
    (h₂ : ω.1 * ω.1ᴴ = 1) (l : Lab) : star (cupVec R ω l) ⬝ᵥ cupVec R ω l = 1 := by
  rw [cupVec, star_dotProduct_isometry _ (by rw [Matrix.conjTranspose_conjTranspose]; exact (R.j_unitary X Y l l).2),
    star_dotProduct_isometry _ (R.map_unitary ω h₁ h₂ l l).1]
  simp [dotProduct, Pi.single_apply]

/-- **A unitary cup between words whose reversed pair has the label counts of the unit is standard** (Lemma 17.9):
the label-count matrices of the two words are mutually inverse permutation matrices, so the two fibres at
a pair of labels are both empty or both one-dimensional, and on the one-dimensional ones the component is the entry of
the cup vector, of norm one. -/
theorem CupStandard.of_unitary_counts {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (h₁ : ω.1ᴴ * ω.1 = 1)
    (h₂ : ω.1 * ω.1ᴴ = 1)
    (hYX : ∀ a c, ∑ m, Fintype.card (R.Idx Y a m) * Fintype.card (R.Idx X m c) = if a = c then 1 else 0) :
    CupStandard R ω := by
  classical
  have hXY : ∀ a c, ∑ m, Fintype.card (R.Idx X a m) * Fintype.card (R.Idx Y m c) = if a = c then 1 else 0 :=
    fun a c => by rw [← R.card_tensor_word, ← R.card_eq_of_unitaryMap ω h₁ h₂, R.unit_dim]
  intro l m
  obtain ⟨b₀, ⟨hb₀1, hb₀0⟩, -⟩ := exists_unique_column_of_mul_eq_one (fun a b => Fintype.card (R.Idx Y a b))
    (fun a b => Fintype.card (R.Idx X a b)) hYX hXY l
  obtain ⟨c₀, ⟨hc₀1, hc₀0⟩, -⟩ := exists_unique_column_of_mul_eq_one (fun a b => Fintype.card (R.Idx X b a))
    (fun a b => Fintype.card (R.Idx Y b a))
    (fun a c => (Finset.sum_congr rfl fun m _ => mul_comm _ _).trans ((hYX c a).trans (if_congr eq_comm rfl rfl)))
    (fun a c => (Finset.sum_congr rfl fun m _ => mul_comm _ _).trans ((hXY c a).trans (if_congr eq_comm rfl rfl)))
    l
  have hsum := hXY l l
  rw [Fintype.sum_eq_single c₀ fun m' hm' => by rw [show Fintype.card (R.Idx X l m') = 0 from hc₀0 m' hm', zero_mul],
    ite_eq_left rfl, show Fintype.card (R.Idx X l c₀) = 1 from hc₀1, one_mul] at hsum
  have hcb : c₀ = b₀ := by
    by_contra hne
    rw [show Fintype.card (R.Idx Y c₀ l) = 0 from hb₀0 c₀ hne] at hsum
    exact absurd hsum (by norm_num)
  by_cases hm : m = c₀
  · subst hm
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card (R.Idx X l m) = 1 from hc₀1)
    obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hsum
    have hcs : Fintype.card (Σ m', R.Idx X l m' × R.Idx Y m' l) = 1 := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_prod]
      rw [hXY l l, ite_eq_left rfl]
    have hs : ∀ s : (Σ m', R.Idx X l m' × R.Idx Y m' l), s = ⟨m, (i₀, j₀)⟩ := fun s =>
      Fintype.card_le_one_iff.mp hcs.le s _
    have hv : star (cupComp R ω l m i₀ j₀) * cupComp R ω l m i₀ j₀ = 1 := by
      have hn := cupVec_norm_one R ω h₁ h₂ l
      rw [dotProduct, Fintype.sum_eq_single ⟨m, (i₀, j₀)⟩ fun s hs' => absurd (hs s) hs'] at hn
      exact hn
    refine ⟨?_, ?_⟩
    · ext i i'
      rw [hi₀ i, hi₀ i', Matrix.one_apply_eq, Matrix.mul_apply,
        Fintype.sum_eq_single j₀ fun j hj => absurd (hj₀ j) hj, Matrix.conjTranspose_apply, mul_comm]
      exact hv
    · ext j j'
      rw [hj₀ j, hj₀ j', Matrix.one_apply_eq, Matrix.mul_apply,
        Fintype.sum_eq_single i₀ fun i hi => absurd (hi₀ i) hi, Matrix.conjTranspose_apply]
      exact hv
  · have hX0 : Fintype.card (R.Idx X l m) = 0 := hc₀0 m hm
    have hY0 : Fintype.card (R.Idx Y m l) = 0 := hb₀0 m (hcb ▸ hm)
    have := Fintype.card_eq_zero_iff.mp hX0
    have := Fintype.card_eq_zero_iff.mp hY0
    exact ⟨by ext i; exact isEmptyElim i, by ext j; exact isEmptyElim j⟩

/-- The label counts of a word followed by the empty word are those of the word. -/
theorem card_tensor_empty (X : Word L) (a c : Lab) :
    Fintype.card (R.Idx (.tensor X .empty) a c) = Fintype.card (R.Idx X a c) := by
  rw [R.card_tensor_word]
  simp only [R.unit_dim, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Counts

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

section Lines

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecord.TypedRecordTables Lp}
  (ρ : TypedRecord.CompiledRoles T L.period W) (σ' : Fin T.letters → CompiledLetter L.period)
  (hσ : ∀ x, σ' (ρ.letter x) = x)

/-- **The cup of a line of the record palette is unitary** (Lemma 17.9): the line cup of the palette, which reads
as one, followed by the inverse right unitor and the associator. -/
theorem recordLineCup_unitary (r : Fin L.period) (d : Bool) :
    ((recordLetterBends P words ρ σ' hσ).cupF (.line r d))ᴴ * (recordLetterBends P words ρ σ' hσ).cupF (.line r d) = 1 ∧
      (recordLetterBends P words ρ σ' hσ).cupF (.line r d) * ((recordLetterBends P words ρ σ' hσ).cupF (.line r d))ᴴ =
        1 := by
  have hgen : ((recordPalette P words).read' (.gen (.pal (.lineCup (-r, !d)))))ᴴ *
      (recordPalette P words).read' (.gen (.pal (.lineCup (-r, !d)))) = 1 ∧
      (recordPalette P words).read' (.gen (.pal (.lineCup (-r, !d)))) *
        ((recordPalette P words).read' (.gen (.pal (.lineCup (-r, !d)))))ᴴ = 1 :=
    ⟨stateLineCup_adj_mul P words (-r) (!d), stateLineCup_mul_adj P words (-r) (!d)⟩
  exact read'_cast_unitary _ _ (read'_cast_unitary _ _ (read'_comp_unitary _ _ hgen
    (read'_comp_unitary _ _ (read'_adjoint_unitary _ (read'_unitR_unitary _ _)) (read'_assoc_unitary _ _ _ _))))

/-- **The cups of the lines in the letter bends of the record palette are standard in every regular
fibre** (Lemmas 17.9 and 17.19): they are the cups of the lines of the record palette
(`recordZLetterBends_cupF`), unitary
(`recordLineCup_unitary`), and the cup of the dual line gives the label counts of the reversed pair
(`CupStandard.of_unitary_counts`). -/
theorem recordZ_bendCup_line_standard (Z : ZChart P words) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (Rf : RegularFibre (recordZPalette P words Z) Lab) (r : Fin L.period) (b : Bool) :
    CupStandard Rf ⟨(recordZLetterBends ρ σ' hσ Z).cupF (.line r b),
      ((recordZLetterBends ρ σ' hσ Z).cupF_real (.line r b)).mem⟩ := by
  have hline : ∀ x : CompiledLetter L.period, (∃ r b, x = .line r b) →
      ((recordZLetterBends ρ σ' hσ Z).cupF x)ᴴ * (recordZLetterBends ρ σ' hσ Z).cupF x = 1 ∧
        (recordZLetterBends ρ σ' hσ Z).cupF x * ((recordZLetterBends ρ σ' hσ Z).cupF x)ᴴ = 1 := by
    rintro x ⟨r', b', rfl⟩
    rw [recordZLetterBends_cupF ρ σ' hσ Z (.line r' b') fun o h => by cases h]
    exact recordLineCup_unitary P words ρ σ' hσ r' b'
  have h := hline (.line r b) ⟨r, b, rfl⟩
  have hd := hline (CompiledLetter.dualL (.line r b)) ⟨-r, !b, rfl⟩
  refine CupStandard.of_unitary_counts Rf _ h.1 h.2 fun a c => ?_
  have hc := Rf.card_eq_of_unitaryMap ⟨_, ((recordZLetterBends ρ σ' hσ Z).cupF_real
    (CompiledLetter.dualL (.line r b))).mem⟩ hd.1 hd.2 a c
  rw [Rf.unit_dim, Rf.card_tensor_word] at hc
  simp only [card_tensor_empty Rf, CompiledLetter.dualL_dualL] at hc
  simp only [card_tensor_empty Rf]
  exact hc.symm

end Lines

section AllLetters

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

/-- **The cup of every letter in the letter bends of the record palette is standard where the COPY cup of the strand
is** Lemmas 17.8 and 17.16 and Theorem 17.23: the lines in every regular fibre (`recordZ_bendCup_line_standard`),
the other letters through the record COPY cup and the pure bends (`recordZ_bendCup_standard`). -/
theorem recordZ_bendCup_standard_all (hA : CupStandard (R.regularFibre Pl) (stateCupA P words))
    (x : CompiledLetter L.period) :
    CupStandard ((recordZReading Z R).regularFibre Pl)
      ⟨(recordZLetterBends ρ σ' hσ Z).cupF x, ((recordZLetterBends ρ σ' hσ Z).cupF_real x).mem⟩ := by
  cases x with
  | line r b => exact recordZ_bendCup_line_standard P words ρ σ' hσ Z _ r b
  | even => exact recordZ_bendCup_standard P words Pl ρ σ' hσ Z R hA _ fun r b h => by cases h
  | odd o => exact recordZ_bendCup_standard P words Pl ρ σ' hσ Z R hA _ fun r b h => by cases h

end AllLetters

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
