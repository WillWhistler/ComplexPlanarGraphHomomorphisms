module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePalette
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ChartCompress
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePaths

/-!
# The charts of letters into the state coordinates

A field line is left untagged: the line permutation specifies the other incident label from either one, and its
homogeneous coordinate is unique at that pair of labels; the actual bounded arrays are used, projected to the selected
input and output (Lemmas 17.19 and 17.27). Letters `x` with palette letters `σ x`, coordinates
`Fin (dW x)`, and a reading `eL x` of these coordinates on the realized word of `σ x`. The chart of a letter into the
state coordinates (`stateChart`) is the chart of the state palette on its palette letter (`stateIota`) read in the
coordinates of the letter; it is an isometry (`stateChart_iso`), and the chart of a list of letters is the chart of
the state palette on its palette word (`wordIsoChart_stateChart`), read in the coordinates of the realized word
(`stateRealIdx`).

The map of the state palette of an atom (`stateAtomGen`) is the compression by these charts of the atom matrix read
on the realized words (`stateRealAtom`), whenever that reading is a generated map of the code alphabet with the
extras; the matrix of that map in the coordinates of the letters is then the compression of the atom matrix by the
charts of its words (`physMatP_stateAtomGen`), which is the hypothesis `hgenS` of `hrec_of_charts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter letterWordL rL lineExtAlph statePalette stateChartL
  stateIota stateIota_iso stateDim)
open Matrix
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {n : ℕ} (σ : Fin n → PLetter L.period) (dW : Fin n → ℕ)
  (eL : ∀ x, Fin (dW x) ≃ Index (lineExtAlph P words).dim (letterWordL P (σ x)))

/-! ## The charts of the letters -/

/-- The coordinates of a letter in the state palette are the state coordinates of its palette letter. -/
def stateLetterIdx (x : Fin n) : Fin (physDim (statePalette P words) σ x) ≃ Fin (stateDim P (σ x)) :=
  Equiv.refl _

/-- **The chart of a letter into the state coordinates**: the chart of the state palette on its palette letter,
read in the coordinates of the letter. -/
def stateChart (x : Fin n) : Matrix (Fin (dW x)) (Fin (physDim (statePalette P words) σ x)) ℂ :=
  (stateIota P words (σ x)).submatrix (eL x) (stateLetterIdx P words σ x)

/-- **The chart of a letter into the state coordinates is an isometry.** -/
theorem stateChart_iso (x : Fin n) : (stateChart P words σ dW eL x)ᴴ * stateChart P words σ dW eL x = 1 := by
  rw [stateChart, conjTranspose_submatrix, submatrix_mul_equiv, stateIota_iso, submatrix_one_equiv]

/-- **The coordinates of a list of letters, read on the realized word of its palette word.** -/
def stateRealIdx : ∀ w : List (Fin n), WordIdx dW w ≃ Index (lineExtAlph P words).dim (rL P words (ofList σ w))
  | [] => Equiv.refl Unit
  | x :: w => Equiv.prodCongr (eL x) (stateRealIdx w)

/-- The coordinates of a list of letters in the state palette, read in the state coordinates of its palette word. -/
def stateWordIdx (w : List (Fin n)) :
    WordIdx (physDim (statePalette P words) σ) w ≃ Index (stateDim P) (ofList σ w) :=
  wordEquiv (statePalette P words) σ w

/-- **The chart of a list of letters is the chart of the state palette on its palette word**, read in the
coordinates of the realized word and in the state coordinates. -/
theorem wordIsoChart_stateChart : ∀ w : List (Fin n),
    wordIsoChart (stateChart P words σ dW eL) w =
      (stateChartL P words (ofList σ w)).submatrix (stateRealIdx P words σ dW eL w) (stateWordIdx P words σ w)
  | [] => by
    ext i j
    rfl
  | x :: w => by
    ext ⟨i₀, i⟩ ⟨j₀, j⟩
    have h := congrFun (congrFun (wordIsoChart_stateChart w) i) j
    show stateChart P words σ dW eL x i₀ j₀ * wordIsoChart (stateChart P words σ dW eL) w i j = _
    rw [h]
    rfl

/-! ## The maps of the state palette of the atoms -/

section Atoms

variable {A : Type} {inp out : A → List (Fin n)} (Mw : ∀ a, Matrix (WordIdx dW (out a)) (WordIdx dW (inp a)) ℂ)

/-- **The matrix of an atom read on the realized words** of the palette words of its input and output. -/
abbrev stateRealAtom (a : A) :
    Mat (lineExtAlph P words).dim (rL P words (ofList σ (inp a))) (rL P words (ofList σ (out a))) :=
  (Mw a).submatrix (stateRealIdx P words σ dW eL (out a)).symm (stateRealIdx P words σ dW eL (inp a)).symm

open Classical in
/-- **The map of the state palette of an atom**: the compression by the state charts of its matrix read on the
realized words, when that reading is a generated map of the code alphabet with the extras. -/
def stateAtomGen (a : A) : (statePalette P words).homSpan (ofList σ (inp a)) (ofList σ (out a)) :=
  if h : stateRealAtom P words σ dW eL Mw a ∈
      (lineExtAlph P words).homSpan (rL P words (ofList σ (inp a))) (rL P words (ofList σ (out a))) then
    ⟨_, (statePalette P words).gen_mem ⟨_, h⟩⟩
  else 0

/-- **The map of the state palette of an atom is the compression of its matrix** by the charts of its words, when
the matrix read on the realized words is a generated map of the code alphabet with the extras. -/
theorem physMatP_stateAtomGen (a : A)
    (h : stateRealAtom P words σ dW eL Mw a ∈
      (lineExtAlph P words).homSpan (rL P words (ofList σ (inp a))) (rL P words (ofList σ (out a)))) :
    physMatP (statePalette P words) σ (stateAtomGen P words σ dW eL Mw) a =
      (wordIsoChart (stateChart P words σ dW eL) (out a))ᴴ * Mw a *
        wordIsoChart (stateChart P words σ dW eL) (inp a) := by
  have hM : Mw a = (stateRealAtom P words σ dW eL Mw a).submatrix (stateRealIdx P words σ dW eL (out a))
      (stateRealIdx P words σ dW eL (inp a)) := by
    ext i j
    show Mw a i j = Mw a ((stateRealIdx P words σ dW eL (out a)).symm (stateRealIdx P words σ dW eL (out a) i))
      ((stateRealIdx P words σ dW eL (inp a)).symm (stateRealIdx P words σ dW eL (inp a) j))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [wordIsoChart_stateChart, wordIsoChart_stateChart]
  conv_rhs => rw [hM]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  show ((stateAtomGen P words σ dW eL Mw a).1).submatrix (stateWordIdx P words σ (out a))
    (stateWordIdx P words σ (inp a)) = _
  simp only [stateAtomGen, h, ↓reduceDIte]
  rfl

end Atoms

end SymPlGH.Evaluation.Ordinary.TypedRecord
