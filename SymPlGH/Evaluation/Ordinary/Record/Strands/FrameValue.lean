module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLink

/-!
# The coordinate value of an expression through the frames

See Lemma 17.27.

The coordinate value of a plane expression (the contraction of its atom matrices, with no labels) is
intertwined with the labelled evaluation of a family of blocks by the frames of the words, as soon as
every atom matrix applied to the frame of its input word along any label path is the sum over the output
paths of the frames of the output word times the blocks, and the blocks keep the end labels
(`value_frame`). The tensor product of the coordinate value sums over all pairs of output paths of the
two factors; the blocks keep the end labels, so only pairs with a common middle label contribute, and
these are the paths of the concatenation. For a closed expression the coordinate value is the labelled
evaluation at every exterior label (`value_frame_closed`). No consistency of labels on the strand
coordinates is used: the frames carry the labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Matrix Kronecker BigOperators

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {dS dP : Fin n → ℕ}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dP (out a)) (WordIdx dP (inp a)) ℂ)

variable (W : ∀ x (_ _ : Λ), Matrix (Fin (dS x)) (Fin (dP x)) ℂ)
  (M : ∀ a, Matrix (WordIdx dS (out a)) (WordIdx dS (inp a)) ℂ)

/-- **The frame operator of a word**: the frames of the word along all label paths, side by side. -/
def frameOp (w : List (Fin n)) : Matrix (WordIdx dS w) (Path Λ w × WordIdx dP w) ℂ :=
  fun j x => wordFrame W w x.1 j x.2

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
