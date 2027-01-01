module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXAddPass
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCentre

/-!
# The fusion of the scaled pins of the grade reader in the palette with the extras

Lemma 17.15 (`mu (Phat_a ⊗ Phat_b) mu^* = Phat_(f(a,b)) / s` for a finite abelian group law `f` on the labels),
Lemmas 17.8 and 17.16.

The product of the indices of a bijection onto a commutative group is commutative and associative and cancels on the
right (`gradeIdxMul_comm`, `gradeIdxMul_assoc`, `gradeIdxMul_right_cancel`; the neutral index is its unit,
`gradeIdxMul_one_left`). The coisometries of strong fusion of the opened grades of a unit component
(`OpenedGrades.coisometry`) are carried to the component with the extras by its reading, a dagger tensor functor
(`coisometry_map`), and into the palette with the extras by the inclusion conjugated by the identifications of the
strand ranges (`coisometry_conj`), where the product of the strand and the scaled pins are the conjugated included
product and grade projectors (`statePalette_mulReadA`, `statePalette_pinA_incl`): the scaled pins are a scaled
coisometry for the product of the strand, `|Γ| (π_a ⊗ π_b) μ ((π_a ⊗ π_b) μ)* = π_(a+b)`, the indices multiplying
as the grades of the points (`statePalette_coisometryR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

/-! ## The group law of the indices -/

section GradeIndex

variable {Γ : Type*} [CommGroup Γ] {ι : Type*} {f : ι → Γ} (hf : Function.Bijective f)

/-- The product of indices is commutative. -/
theorem gradeIdxMul_comm (a b : ι) : gradeIdxMul hf a b = gradeIdxMul hf b a :=
  hf.1 (by rw [gradeIdxMul_apply hf, gradeIdxMul_apply hf, mul_comm])

/-- The product of indices is associative. -/
theorem gradeIdxMul_assoc (a b c : ι) :
    gradeIdxMul hf (gradeIdxMul hf a b) c = gradeIdxMul hf a (gradeIdxMul hf b c) :=
  hf.1 (by rw [gradeIdxMul_apply hf, gradeIdxMul_apply hf, gradeIdxMul_apply hf, gradeIdxMul_apply hf, mul_assoc])

/-- The product of indices cancels on the right. -/
theorem gradeIdxMul_right_cancel {a b : ι} (k : ι) (h : gradeIdxMul hf a k = gradeIdxMul hf b k) : a = b :=
  hf.1 (mul_right_cancel ((gradeIdxMul_apply hf a k).symm.trans ((congrArg f h).trans (gradeIdxMul_apply hf b k))))

end GradeIndex

/-! ## The group law at the opened points -/

section PaletteGroupLaw

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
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

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
set_option quotPrecheck false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁
set_option quotPrecheck false in
local notation "dχ" => paletteDagger₂ (stateDatum P words Kc hG char)
set_option quotPrecheck false in
local notation "Txχ" => toExtComponent (stateDatum P words Kc hG char)
set_option quotPrecheck false in
local notation "pIχ" => projectionIncl (component₂Dagger (stateDatum P words Kc hG char))
set_option quotPrecheck false in
local notation "sχ" => (toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

set_option quotPrecheck false in
local notation "πχ" t => (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (Rχ)
  (statePalettePoints P words Kc hG char D₁ hK) t

set_option maxHeartbeats 1900000 in
/-- **The scaled pins of the grade reader are a scaled coisometry for the product of the strand** in the
palette with the extras (Theorem 17.5): `|Γ| (π_a ⊗ π_b) μ ((π_a ⊗ π_b) μ)* = π_(a+b)`, carried from
the coisometries of strong
fusion of the opened grades by the reading of the unit component and the identifications of the strand ranges. -/
theorem statePalette_coisometryR (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
    (a b : Fin (Fintype.card Kc.Point)) :
    (Fintype.card G.Γ : ℂ) • ((dχ).adjoint (((πχ a) ⊗ₘ (πχ b)) ≫ mulReadA P words (Rχ)) ≫
        (((πχ a) ⊗ₘ (πχ b)) ≫ mulReadA P words (Rχ))) =
      πχ (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel) a b) := by
  have h1 := coisometry_map (Txχ) (toExtComponent_daggerTensor (stateDatum P words Kc hG char))
    (componentMulA P words Kc hG char G)
    ((G.grades.projection (tagGrade P words Kc hG char G hlabel a)).app sχ)
    ((G.grades.projection (tagGrade P words Kc hG char G hlabel b)).app sχ)
    ((G.grades.projection (tagGrade P words Kc hG char G hlabel a * tagGrade P words Kc hG char G hlabel b)).app sχ)
    (Fintype.card G.Γ : ℂ) (G.coisometry _ _) ((Txχ).map (componentMulA P words Kc hG char G))
    (Category.id_comp _).symm
  refine coisometry_conj (pIχ) (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char)))
    (stateStrandIn P words Kc hG char) (stateStrandOut P words Kc hG char)
    (stateStrandOut_comp_in P words Kc hG char) (stateStrandIn_adjoint P words Kc hG char)
    ((Txχ).map (componentMulA P words Kc hG char G))
    ((Txχ).map ((G.grades.projection (tagGrade P words Kc hG char G hlabel a)).app sχ))
    ((Txχ).map ((G.grades.projection (tagGrade P words Kc hG char G hlabel b)).app sχ))
    ((Txχ).map ((G.grades.projection
      (tagGrade P words Kc hG char G hlabel a * tagGrade P words Kc hG char G hlabel b)).app sχ))
    (Fintype.card G.Γ : ℂ) h1 (mulReadA P words (Rχ)) _ _ _
    (statePalette_mulReadA P words Kc hG char D₁ G)
    (statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel a)
    (statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel b) ?_
  rw [statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel,
    gradeIdxMul_apply (tagGrade_bijective P words Kc hG char G hlabel)]
  rfl

end PaletteGroupLaw

end SymPlGH.Evaluation.Ordinary.Palette
