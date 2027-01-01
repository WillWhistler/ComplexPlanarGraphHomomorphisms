module

public import SymPlGH.Evaluation.Ordinary.Record.StateCharts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderLetters

/-!
# The maps of the state palette of matrices on lists of letters

See Lemmas 17.19 and 17.16. The map of the state palette of an atom (`stateAtomGen`) depends on the atom
only through its matrix (`stateAtomGen_eq_stateGenMat`): it is the map of that matrix (`stateGenMat`), zero for the
zero matrix (`stateGenMat_zero`) and carried along equalities of the lists (`stateGenMat_cast`). On a one-letter list
the map of `f ⊗ 1` is the map of `f` on the word of the letter (`stateLetterGen`) followed by the empty word
(`stateGenMat_single`). Every such map is ray-realized: it is the reading of one generator of the state palette, or
zero (`rReal_stateGenMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter letterWordL rL lineExtAlph statePalette stateChartL
  stateIota)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {n : ℕ} (σ : Fin n → PLetter L.period) (dW : Fin n → ℕ)
  (eL : ∀ x, Fin (dW x) ≃ Index (lineExtAlph P words).dim (letterWordL P (σ x)))

open Classical in
/-- **The map of the state palette of a matrix on two lists of letters**: the compression by the state charts of the
matrix read on the realized words, when that reading is a generated map of the code alphabet with the extras. -/
def stateGenMat (u v : List (Fin n)) (N : Matrix (WordIdx dW v) (WordIdx dW u) ℂ) :
    (statePalette P words).homSpan (ofList σ u) (ofList σ v) :=
  if h : N.submatrix (stateRealIdx P words σ dW eL v).symm (stateRealIdx P words σ dW eL u).symm ∈
      (lineExtAlph P words).homSpan (rL P words (ofList σ u)) (rL P words (ofList σ v)) then
    ⟨_, (statePalette P words).gen_mem ⟨_, h⟩⟩
  else 0

end SymPlGH.Evaluation.Ordinary.TypedRecord
