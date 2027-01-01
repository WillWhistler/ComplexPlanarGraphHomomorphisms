module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZCoupons

/-!
# The maps of the palette with field lines on states as maps of the palette of the record

Every compiled letter keeps its own word; for a role `h : S → T` the matrix `i_T h i_S^*` between the whole
words is used (Lemma 17.27). A map of the palette with field lines on states between words of
compiled letters, reindexed to the coordinates of the record, is a map of the palette of the record on its realized
words (`zS`), and it reads there as its own reading between the inclusion of the range of its source word and the
projection onto the range of its target word (`stateZReading_G_zS`). A map read along equalities of its two words is
a map between the equal words (`castMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

universe u v

section Cast

variable {L' : Type} {B : Alphabet L'}

/-- A map read along equalities of its two words is a map between the equal words. -/
theorem castMap_mem {X X' Y Y' : Word L'} (hX : X' = X) (hY : Y' = Y) (A : B.homSpan X Y) :
    A.1.submatrix (Equiv.cast (congrArg (Index B.dim) hY)) (Equiv.cast (congrArg (Index B.dim) hX)) ∈
      B.homSpan X' Y' := by
  subst hX hY
  simp

/-- **A map read along equalities of its two words.** -/
def castMap {X X' Y Y' : Word L'} (hX : X' = X) (hY : Y' = Y) (A : B.homSpan X Y) : B.homSpan X' Y' :=
  ⟨A.1.submatrix (Equiv.cast (congrArg (Index B.dim) hY)) (Equiv.cast (congrArg (Index B.dim) hX)),
    castMap_mem hX hY A⟩

/-- Casting a map along reflexivity leaves it unchanged. -/
@[simp] theorem castMap_rfl {X Y : Word L'} (A : B.homSpan X Y) : castMap rfl rfl A = A := by
  apply Subtype.ext
  simp [castMap]

end Cast

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

/-- **A map of the palette with field lines on states between words of compiled letters as a map of the palette of
the record**, reindexed to the coordinates of the record. -/
def zS (Z : ZChart P words) {X Y : Word (PLetter L.period)} (hX : codeFree X) (hY : codeFree Y)
    (A : (statePalette P words).homSpan X Y) : (stateZPalette P words Z).homSpan X Y :=
  ⟨A.1.submatrix (zIdxS Z Y hY) (zIdxS Z X hX), by
    convert (stateZPalette P words Z).gen_mem
      ⟨_, castMap_mem (zRealize_codeFree X hX) (zRealize_codeFree Y hY) A⟩ using 1
    exact recordZ_reindex Z hX hY A.1⟩

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} (Z : ZChart P words)
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))

/-- **A map of the palette with field lines on states between words of compiled letters reads in the palette of the
record as its own reading** between the inclusion of the range of its source word and the projection onto the range
of its target word. -/
theorem stateZReading_G_zS {X Y : Word (PLetter L.period)} (hX : codeFree X) (hY : codeFree Y)
    (A : (statePalette P words).homSpan X Y) :
    (stateZReading Z R).G (zS Z hX hY A) = inclW Z R X hX ≫ R.G A ≫ outW Z R Y hY := by
  change (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).G (zS Z hX hY A) = _
  rw [GeneratedReading.ofRealizationIn_G_eq]
  simp only [inclW, outW, Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [Category.assoc]
  refine R.G_cast (stateZRealization_realize_codeFree Z X hX) (stateZRealization_realize_codeFree Z Y hY) A _ ?_ _
  dsimp only [SymPlGH.Evaluation.Odd.TypedRealization.chartExpand]
  rw [stateZRealization_chart, stateZRealization_chart]
  rw [show (zS Z hX hY A).1 = A.1.submatrix (zIdxS Z Y hY) (zIdxS Z X hX) from rfl, recordZ_reindex Z hX hY A.1]
  refine (coisometry_conj_submatrix (zChartL Z Y) (zChartL Z X) _ _ _ (zChartL_coisometry Z Y hY)
    (zChartL_coisometry Z X hX)).trans ?_
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.cast_apply, cast_cast]

end SymPlGH.Evaluation.Ordinary.Palette
