module

public import SymPlGH.Evaluation.Symmetric.CodeLetterPass
public import SymPlGH.Evaluation.Symmetric.CodeCopyPass
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePassage

/-!
# The opened points of the code pass every letter and are copied and read one by the code, in the palette

Lemma 17.15 (`c_(K,X)(p_a ⊗ I_X) = I_X ⊗ p_a` for every object `X`), Section 13 (point states use duplication)
and Lemmas 17.6, 17.7 and 17.16, Theorem 17.23 (at the opened points the passages are
literal) and Lemma 17.24. For the palette with field
lines on states over the lifted family:

* the reading in the ranges with the extras of the passage of the code past a letter is the half-braiding of the
  code range past the range of the letter, carried along the code projection (`stateAmbient_letterPass`); both read
  as `(P_y ⊗ P_K) c (P_K ⊗ P_y)` with `c` the passage matrix of the code (`letterPass_read`);
* the coproduct and the counit of the code range are generated maps of the palette on the code letter
  (`stateCodeCopy`, `stateCodeCounit`), read in the ranges with the extras as the coproduct and the counit of the
  code range carried along the code projection (`stateAmbient_copy`, `stateAmbient_counit`).

The code range here is that of `liftFamilyInput`, the input of the first opening of the sheet typed over the
passage of the lifted family, so that code opening data of the lifted family take it as their input. The copy
and counit of the opened points at a reading of the palette are `CopyPassLiteral` and `CounitPassLiteral` (the
passages are `PassLiteral`); `StateCodeLiterals` proves them in the component and in the palette with the extras.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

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
attribute [local instance] projectionInclMonoidal

section Matrices

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq δ]

/-- The reading of the passage of the code past a letter and the half-braiding of the code range carried along
the code projection: both are `(P_y ⊗ P_K) c (P_K ⊗ P_y)`. -/
theorem letterPass_read (C : Matrix β γ ℂ) (c : Matrix α δ ℂ) (K : Matrix α α ℂ) (hK : K = c * cᴴ)
    (H : Matrix (β × α) (α × β) ℂ) :
    ((1 * ((C ⊗ₖ c) * (C ⊗ₖ c)ᴴ)) * ((C ⊗ₖ c) * ((C ⊗ₖ c)ᴴ * H * (c ⊗ₖ C)) * (c ⊗ₖ C)ᴴ)) *
        (1 * ((c * cᴴ) ⊗ₖ (C * Cᴴ))) =
      (((C * Cᴴ) ⊗ₖ (c * cᴴ)) * ((((C * Cᴴ) ⊗ₖ K) * H) * (K ⊗ₖ (C * Cᴴ)))) * ((c * cᴴ) ⊗ₖ (C * Cᴴ)) := by
  subst hK
  have e1 : (C ⊗ₖ c) * (C ⊗ₖ c)ᴴ = (C * Cᴴ) ⊗ₖ (c * cᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  have e2 : (c ⊗ₖ C) * (c ⊗ₖ C)ᴴ = (c * cᴴ) ⊗ₖ (C * Cᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  have e3 : (C ⊗ₖ c) * ((C ⊗ₖ c)ᴴ * H * (c ⊗ₖ C)) * (c ⊗ₖ C)ᴴ =
      ((C ⊗ₖ c) * (C ⊗ₖ c)ᴴ) * H * ((c ⊗ₖ C) * (c ⊗ₖ C)ᴴ) := by
    simp only [Matrix.mul_assoc]
  simp only [Matrix.one_mul]
  rw [e3, e1, e2]

/-- The reading of the coproduct of the code range on the code letter and the coproduct carried along the code
projection: both are `(P_K ⊗ P_K) m P_K`. -/
theorem copy_read (c : Matrix α δ ℂ) (K : Matrix α α ℂ) (hK : K = c * cᴴ) (hc : cᴴ * c = 1)
    (m : Matrix (α × α) α ℂ) :
    (c ⊗ₖ c) * ((c ⊗ₖ c)ᴴ * m * c) * cᴴ =
      (1 * ((c * cᴴ) ⊗ₖ (c * cᴴ))) * ((((c * cᴴ) ⊗ₖ (c * cᴴ)) * ((K ⊗ₖ K) * m)) * (c * cᴴ)) := by
  subst hK
  have hQ : (c * cᴴ) * (c * cᴴ) = c * cᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc cᴴ, hc, Matrix.one_mul]
  have e1 : (c ⊗ₖ c) * (c ⊗ₖ c)ᴴ = (c * cᴴ) ⊗ₖ (c * cᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  have hQQ : ((c * cᴴ) ⊗ₖ (c * cᴴ)) * ((c * cᴴ) ⊗ₖ (c * cᴴ)) = (c * cᴴ) ⊗ₖ (c * cᴴ) := by
    rw [← mul_kronecker_mul, hQ]
  have e3 : (c ⊗ₖ c) * ((c ⊗ₖ c)ᴴ * m * c) * cᴴ = ((c ⊗ₖ c) * (c ⊗ₖ c)ᴴ) * m * (c * cᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [e3, e1, Matrix.one_mul]
  simp only [← Matrix.mul_assoc, hQQ]

/-- The reading of the counit of the code range on the code letter and the counit carried along the code
projection: both are `n P_K`. -/
theorem counit_read (c : Matrix α δ ℂ) (n : Matrix Unit α ℂ) :
    (1 : Matrix Unit Unit ℂ) * ((1 : Matrix Unit Unit ℂ)ᴴ * n * c) * cᴴ =
      ((1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)) * (((1 : Matrix Unit Unit ℂ) * n) * (c * cᴴ)) := by
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc]

end Matrices

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "Φl" => liftTypedFamily L P.hdiag P.scale P.frt
local notation "Kl" => liftCodeOpeningInput L P.hdiag P.scale P.frt

/-- **The input of the first opening of the sheet over the passage of the lifted family**: `liftCodeOpeningInput`,
typed as a code opening input of the passage of `liftTypedFamily`. -/
def liftFamilyInput : Structural.CodeOpeningInput (liftTypedFamily L P.hdiag P.scale P.frt).passage :=
  liftCodeOpeningInput L P.hdiag P.scale P.frt

/-- The family input of the palette is the code opening input of the lift. -/
theorem liftFamilyInput_eq : liftFamilyInput P = liftCodeOpeningInput L P.hdiag P.scale P.frt :=
  rfl

/-- **The coproduct of the code on the code letter**: the coproduct of the code range, a generated map of the code
alphabet with the extras between the realized words. -/
def stateCodeCopy : (statePalette P words).homSpan κ (.tensor κ κ) :=
  ⟨(statePalette P words).read
      (⟨((Kl).mul)ᴴ, code_mem_ext P words ((liftAlph L P.hdiag P.frt).adjoint_mem (Kl).mul_mem)⟩ :
        (statePalette P words).Gen κ (.tensor κ κ)),
    (statePalette P words).gen_mem _⟩

/-- **The counit of the code on the code letter**: the counit of the code range, a generated map of the code
alphabet with the extras. -/
def stateCodeCounit : (statePalette P words).homSpan κ .empty :=
  ⟨(statePalette P words).read
      (⟨((Kl).unit)ᴴ, code_mem_ext P words ((liftAlph L P.hdiag P.frt).adjoint_mem (Kl).unit_mem)⟩ :
        (statePalette P words).Gen κ .empty),
    (statePalette P words).gen_mem _⟩

/-- **The passage of the code past a letter is the half-braiding of the code range** Lemmas 17.6 and 17.16;
Lemma 17.15: read in the ranges with the extras and carried to the code range by the code projection, the passage of
the code letter past a letter is the half-braiding of the code range past the range of the letter. -/
theorem stateAmbient_letterPass (hK : (liftFamilyInput P).code = codePK P.atoms)
    (hY : PassesExtras (Φ := Φl) (E := LineExtra P words) (t := lineExtraMat P words)
      (codeRange Φl (liftFamilyInput P)))
    (y : CompiledLetter L.period) :
    ((stateAmbientReading P words).e κ (.letter (some y))).inv ≫
        (stateAmbientReading P words).G (stateCodePassage P words (.letter (some y))) ≫
          ((stateAmbientReading P words).e (.letter (some y)) κ).hom =
      extCodePassAlong hY (codeRangeIso (Φ := Φl) P words hK) ((stateAmbientReading P words).w (.letter (some y))) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact letterPass_read (stateIota P words (some y)) (codeIso P.atoms) (Kl).code hK
    (codePass Φl Kl (letterWordL P (some y)))

/-- **The coproduct of the code letter reads as the coproduct of the code range** carried along the code
projection, in the ranges with the extras. -/
theorem stateAmbient_copy (hK : (liftFamilyInput P).code = codePK P.atoms) :
    (stateAmbientReading P words).G (stateCodeCopy P words) =
      extCodeCopyAlong (codeRangeIso (Φ := Φl) P words hK) ≫ ((stateAmbientReading P words).e κ κ).inv := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact copy_read (codeIso P.atoms) (Kl).code hK (codeIso_isometry P.atoms) ((Kl).mul)ᴴ

/-- **The counit of the code letter reads as the counit of the code range** carried along the code projection,
in the ranges with the extras. -/
theorem stateAmbient_counit (hK : (liftFamilyInput P).code = codePK P.atoms) :
    (stateAmbientReading P words).G (stateCodeCounit P words) =
      extCodeCounitAlong (codeRangeIso (Φ := Φl) P words hK) ≫ (stateAmbientReading P words).e₀.inv := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact counit_read (codeIso P.atoms) ((Kl).unit)ᴴ

section Literal

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The opened points are copied by the coproduct of the code.** -/
def CopyPassLiteral : Prop :=
  ∀ i, O.pt i ≫ R.G (stateCodeCopy P words) =
    (λ_ (𝟙_ Q)).inv ≫ (O.pt i ⊗ₘ O.pt i) ≫ (R.e (.letter none) (.letter none)).inv

/-- **The opened points are read one by the counit of the code.** -/
def CounitPassLiteral : Prop :=
  ∀ i, O.pt i ≫ R.G (stateCodeCounit P words) = R.e₀.inv

end Literal

end SymPlGH.Evaluation.Ordinary.Palette
