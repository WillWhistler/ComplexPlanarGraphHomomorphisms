module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateAtoms

/-!
# Compression of the atoms by isometric charts of the letters

A field line is left untagged: the line permutation specifies the other incident label from either one, and its
homogeneous coordinate is unique at that pair of labels; the actual bounded arrays are used, projected to the selected
input and output (Lemmas 17.19 and 17.27). Every letter carries an isometric chart `ι x` from fewer
coordinates into its coordinates (`(ι x)ᴴ * ι x = 1`). The chart of a word is the Kronecker product of the charts of
its letters (`wordIsoChart`), with range projection `wordIsoRange`. When every atom of a plane expression maps the
chart range of its input word into the chart range of its output word, the value of the expression with every atom
compressed by the charts, `(chart)ᴴ * M * chart`, is the compression of its value (`value_compress`); on a closed
expression the two values agree (`value_compress_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record LabelProp Matrix
open scoped Matrix Kronecker

section Charts

variable {n : ℕ} {dW dS : Fin n → ℕ} (ι : ∀ x, Matrix (Fin (dW x)) (Fin (dS x)) ℂ)

/-- **The chart of a word**: the Kronecker product of the charts of its letters. -/
def wordIsoChart : ∀ w : List (Fin n), Matrix (WordIdx dW w) (WordIdx dS w) ℂ
  | [] => 1
  | x :: w => ι x ⊗ₖ wordIsoChart w

/-- **The range projection of the chart of a word.** -/
def wordIsoRange (w : List (Fin n)) : Matrix (WordIdx dW w) (WordIdx dW w) ℂ := wordIsoChart ι w * (wordIsoChart ι w)ᴴ

variable {ι}

/-- **The chart of a word is an isometry** when the charts of its letters are. -/
theorem wordIsoChart_iso (hiso : ∀ x, (ι x)ᴴ * ι x = 1) : ∀ w, (wordIsoChart ι w)ᴴ * wordIsoChart ι w = 1
  | [] => by simp [wordIsoChart]
  | x :: w => by
    show (ι x ⊗ₖ wordIsoChart ι w)ᴴ * (ι x ⊗ₖ wordIsoChart ι w) = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hiso, wordIsoChart_iso hiso w]
    exact one_kronecker_one

/-- The range projection of a word chart fixes the chart. -/
theorem wordIsoRange_mul_chart (hiso : ∀ x, (ι x)ᴴ * ι x = 1) (w : List (Fin n)) :
    wordIsoRange ι w * wordIsoChart ι w = wordIsoChart ι w := by
  rw [wordIsoRange, Matrix.mul_assoc, wordIsoChart_iso hiso w, Matrix.mul_one]

/-- The range projection of a word chart is idempotent. -/
theorem wordIsoRange_idem (hiso : ∀ x, (ι x)ᴴ * ι x = 1) (w : List (Fin n)) :
    wordIsoRange ι w * wordIsoRange ι w = wordIsoRange ι w := by
  unfold wordIsoRange
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (wordIsoChart ι w)ᴴ, wordIsoChart_iso hiso w, Matrix.one_mul]

/-- **The chart of a concatenation** is the Kronecker product of the charts of the two parts. -/
theorem wordIsoChart_append : ∀ u u' : List (Fin n), wordIsoChart ι (u ++ u') =
    (wordIsoChart ι u ⊗ₖ wordIsoChart ι u').submatrix (appendEquiv dW u u') (appendEquiv dS u u')
  | [], u' => by
    ext i j
    simp [wordIsoChart, appendEquiv, kroneckerMap_apply]
  | x :: u, u' => by
    ext ⟨i₀, i⟩ ⟨j₀, j⟩
    show (ι x ⊗ₖ wordIsoChart ι (u ++ u')) (i₀, i) (j₀, j) =
      ((ι x ⊗ₖ wordIsoChart ι u) ⊗ₖ wordIsoChart ι u') (appendEquiv dW (x :: u) u' (i₀, i))
        (appendEquiv dS (x :: u) u' (j₀, j))
    rw [appendEquiv_cons_apply, appendEquiv_cons_apply, wordIsoChart_append u u']
    simp only [kroneckerMap_apply, submatrix_apply, mul_assoc]

/-- The range projection of a concatenated word is the Kronecker product of the projections,
    reindexed. -/
theorem wordIsoRange_append (u u' : List (Fin n)) : wordIsoRange ι (u ++ u') =
    (wordIsoRange ι u ⊗ₖ wordIsoRange ι u').submatrix (appendEquiv dW u u') (appendEquiv dW u u') := by
  rw [wordIsoRange, wordIsoChart_append, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul]
  rfl

variable {A : Type} {inp out : A → List (Fin n)}

end Charts

end SymPlGH.Evaluation.Ordinary.TypedRecord
