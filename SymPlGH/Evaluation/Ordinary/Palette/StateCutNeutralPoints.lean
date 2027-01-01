module

public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCentre
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteAddPass
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCentreFactors
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPin
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsA
public import SymPlGH.Evaluation.Ordinary.Palette.StateVacPin
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The points of the neutral sector and the code points at the pointed cut category of the palette with the extras

Theorems 17.1 and 17.23 and Lemmas 17.15, 17.16, 17.19 and 17.27. The coordinate algebra of a
special dagger Frobenius matrix on a nonempty set of coordinates has an even
block (`coordAlgebra_blocks_ne_zero`). At the pointed cut category of a selected orbit of the palette with the
extras, for a cap-orthonormal basis of the fibre of an even neutral part: the points of the neutral sector are
orthonormal, with product and unit coordinates and the pin scale `d^(-1/2)` (`cutN_orth`, `cutN_mul`, `cutN_unit`,
`cutN_pinScales`); the opened points of the code pass the passages of the code and of the letters, are copied and add
along the products of the grades at the cut when they do so in the palette (`cutSO_codePass`, `cutSO_letter`,
`cutSO_copy`, `cutSO_add`), and the read vacuum at the cut is the opened point of the neutral grade
(`cutSO_vacuum`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open scoped Matrix Kronecker

without_info_trees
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

without_info_trees
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## The blocks of a coordinate algebra with points -/

section Blocks

open SymPlGH.Algebra.SuperStar FinSuperStarAlgebra in
/-- **The coordinate algebra of a special dagger Frobenius matrix on a nonempty set of coordinates has an even
block**: with no blocks its unit, the sum of the blocks, vanishes, so every coordinate vector vanishes. -/
theorem coordAlgebra_blocks_ne_zero {k : ℕ} {M : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
    (laws : SpecialDaggerFrobeniusMatrix M (colOf ev) 1) (hn : star ev ⬝ᵥ ev = k)
    (Zb : (coordAlgebra laws hn).EvenBlocks) (hk : k ≠ 0) : Zb.r ≠ 0 := by
  intro h0
  have : IsEmpty (Fin Zb.r) := by rw [h0]; infer_instance
  have hu : (coordAlgebra laws hn).u = 0 := by
    rw [← Zb.sum, Finset.univ_eq_empty, Finset.sum_empty]
  have hx : ∀ x : Fin (coordAlgebra laws hn).N → ℂ, x = 0 := fun x => by
    have h := (coordAlgebra laws hn).unit_left x
    have hv : vecTensor (coordAlgebra laws hn).u x = 0 := by
      rw [hu]
      funext ij
      simp [vecTensor]
    rw [hv, Matrix.mulVec_zero] at h
    exact h.symm
  have i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  exact one_ne_zero (congrFun (hx fun _ => 1) i)

end Blocks

section Objects


without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rp" => statePaletteReading P words Kc hG char D₁

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "hRp" => statePaletteReading_unitDetects P words Kc hG char D₁

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Op" => statePalettePoints P words Kc hG char D₁ hK

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "ιN" => stateNeutralι D₁ τ hsa htw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "SR0" => stateCutReading P words Kf passageUnitary N S Rp hRp

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "SO0" => stateCutPoints P words Kf passageUnitary N S Rp hRp Op

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "u0" => stateCutNeutralPt P words Ssym Kf passageUnitary N S Rp hRp ιN b

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "sd" => (((Real.sqrt G.d : ℝ) : ℂ))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "sN0" => (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "t1" => gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel)

without_info_trees
variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))
  (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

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

without_info_trees
variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

without_info_trees
end Objects

end SymPlGH.Evaluation.Ordinary.Palette
