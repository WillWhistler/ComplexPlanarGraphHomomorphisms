module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePass
public import SymPlGH.Evaluation.Ordinary.Palette.LineZeroGrade

/-!
# The passage of the code past every word as the braiding of the code range

Lemma 17.6, Lemma 17.8 (the pair passage on `E` is the restriction of the cabled passage),
Lemmas 17.7, 17.9 and 17.16, Theorem 17.23 (realized words). The code letter of the palette with field
lines on states is read on the code range `(V V, P_K)` of the lifted family, every other letter on the range of its
chart in its realized word. The passage of the code past a word `X` of the palette (`stateCodePassage`) is the
braiding of the code range past the realized word of `X` (`codePass`), compressed by the charts.

* When the code passes the extras of the palette (`LineCodePasses`), the code passes every generated map of the code
  alphabet with the extras (`codePass_natural_ext`, from `passes_extMap`), so the passage is natural for every map of
  the palette (`stateCodePassage_natural`), the maps of the palette being compressions of generated maps by the
  charts.
* Past the code letter it is the passage of the generator of the palette (`stateCodePassage_code`), the charts of the
  code letter in the two palettes being the same isometry onto the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric.CodeOpeningData
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

section Generic

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  {E : Word Unit → Word Unit → Type} {t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y}

/-- The passage matrix of the code is a generated map. -/
theorem codePass_mem (W : Word Unit) :
    codePass Φ Kin W ∈ F₁.homSpan (.tensor Structural.pair W) (.tensor W Structural.pair) :=
  (β_ (codeRange Φ Kin) (strictWord Φ W)).hom.hom.f.2

end Generic

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "Φl" => liftTypedFamily L P.hdiag P.scale P.frt
local notation "Kl" => liftCodeOpeningInput L P.hdiag P.scale P.frt

/-- **The chart of a word of the palette is an isometry.** -/
theorem stateChartL_isometry : ∀ X : Word (PLetter L.period),
    (stateChartL P words X)ᴴ * stateChartL P words X = 1
  | .empty => by
    change (1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ) = 1
    rw [conjTranspose_one, Matrix.one_mul]
  | .letter a => stateIota_iso P words a
  | .tensor X Y => by
    change (stateChartL P words X ⊗ₖ stateChartL P words Y)ᴴ * (stateChartL P words X ⊗ₖ stateChartL P words Y) = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, stateChartL_isometry X, stateChartL_isometry Y,
      one_kronecker_one]

/-- The braiding of the code range of the lifted family past the realized word of `X`, on the coordinates of the
realized words of `X` and of the code letter. -/
abbrev stateCodePassMat (X : Word (PLetter L.period)) :
    Matrix (Index (lineExtAlph P words).dim (rL P words X) × Index (lineExtAlph P words).dim (rL P words κ))
      (Index (lineExtAlph P words).dim (rL P words κ) × Index (lineExtAlph P words).dim (rL P words X)) ℂ :=
  codePass Φl Kl (rL P words X)

/-- The braiding of the code range past a realized word is a generated map with the extras. -/
theorem stateCodePassMat_mem (X : Word (PLetter L.period)) :
    (stateCodePassMat P words X : Word.Mat (lineExtAlph P words).dim (rL P words (.tensor κ X))
      (rL P words (.tensor X κ))) ∈ (lineExtAlph P words).homSpan (rL P words (.tensor κ X)) (rL P words (.tensor X κ)) :=
  code_mem_ext P words (codePass_mem (rL P words X))

/-- **The passage of the code past a word of the palette** (Section 17): the braiding of the code range
of the lifted family past the realized word, compressed by the charts. -/
def stateCodePassage (X : Word (PLetter L.period)) :
    (statePalette P words).homSpan (.tensor κ X) (.tensor X κ) :=
  ⟨(statePalette P words).read
      (⟨stateCodePassMat P words X, stateCodePassMat_mem P words X⟩ :
        (statePalette P words).Gen (.tensor κ X) (.tensor X κ)),
    (statePalette P words).gen_mem _⟩

/-- The compression of a passage absorbing the code projection on its input, and of its expansion through the
chart of the code letter, by an isometry onto the code: both are the compression of the passage. -/
theorem code_passage_compress {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (c : Matrix α β ℂ) (hc : cᴴ * c = 1) (H H' : Matrix (α × α) (α × α) ℂ) (hH : H = H') :
    (c ⊗ₖ c)ᴴ * (H * ((c * cᴴ) ⊗ₖ (1 : Matrix α α ℂ))) * (c ⊗ₖ c) =
      (c ⊗ₖ c)ᴴ * ((((1 : Matrix α α ℂ) * c) ⊗ₖ ((1 : Matrix α α ℂ) * c)) * ((c ⊗ₖ c)ᴴ * H' * (c ⊗ₖ c)) *
        (((1 : Matrix α α ℂ) * c) ⊗ₖ ((1 : Matrix α α ℂ) * c))ᴴ) * (c ⊗ₖ c) := by
  subst hH
  have iso : (c ⊗ₖ c)ᴴ * (c ⊗ₖ c) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hc, one_kronecker_one]
  have hP : ((c * cᴴ) ⊗ₖ (1 : Matrix α α ℂ)) * (c ⊗ₖ c) = c ⊗ₖ c := by
    rw [← mul_kronecker_mul, Matrix.mul_assoc, hc, Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.one_mul]
  calc (c ⊗ₖ c)ᴴ * (H * ((c * cᴴ) ⊗ₖ (1 : Matrix α α ℂ))) * (c ⊗ₖ c)
      = (c ⊗ₖ c)ᴴ * H * (((c * cᴴ) ⊗ₖ (1 : Matrix α α ℂ)) * (c ⊗ₖ c)) := by
        simp only [Matrix.mul_assoc]
    _ = ((c ⊗ₖ c)ᴴ * (c ⊗ₖ c)) * ((c ⊗ₖ c)ᴴ * H * (c ⊗ₖ c)) * ((c ⊗ₖ c)ᴴ * (c ⊗ₖ c)) := by
        rw [hP, iso, Matrix.one_mul, Matrix.mul_one]
    _ = (c ⊗ₖ c)ᴴ * ((c ⊗ₖ c) * ((c ⊗ₖ c)ᴴ * H * (c ⊗ₖ c)) * (c ⊗ₖ c)ᴴ) * (c ⊗ₖ c) := by
        simp only [Matrix.mul_assoc]

/-- **Past the code letter the passage of the code is the passage of the generator of the palette**: both are
the compression of the crossing of the pair past the pair by the isometry onto the code. -/
theorem stateCodePassage_code : stateCodePassage P words κ = statePassage P words κ := by
  apply Subtype.ext
  have e : stateCodePassMat P words κ = _ := codePassK_eq Φl Kl Structural.pair
  change (stateChartL P words κ ⊗ₖ stateChartL P words κ)ᴴ * stateCodePassMat P words κ *
    (stateChartL P words κ ⊗ₖ stateChartL P words κ) = _
  rw [e]
  exact code_passage_compress (Structural.codeIso P.atoms) (Structural.codeIso_isometry P.atoms) _ (crossPairM P.tri)
    (crossPairM_eq_crossing P.tri (codePK P.atoms)).symm

end SymPlGH.Evaluation.Ordinary.Palette
