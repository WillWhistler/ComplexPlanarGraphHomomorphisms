module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterForm
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCopyDichotomy

/-!
# The action of a pinned state through a pinned map is pinned (Lemma 15.17)

Lemma 15.17 (the realization along the frame chain is pinned at the images of the old pins),
Lemma 15.17 (the copy at a slot read through the turned action).

When the value at the unit of a map `G` is pinned, `U(G) = Σ_t F_t ⊗ P_t`, and that of a state `c` is pinned at the
same factors, `U(c) = Σ_t F_t ⊗ C_t`, with the factors `F_t` orthogonal idempotents, the action of `c` through `G` is
pinned with the products as blocks: `U(G ∘ (c ⊗ 1)) = Σ_t F_t ⊗ P_t (C_t ⊗ 1)`
(`RecordDatum.unitValC_stateActO_pinned`),
`C_t ⊗ 1` the column `C_t` beside the identity of the word (`RecordDatum.colExt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A column of a word beside the identity of a second word.** -/
def colExt {H : List (Fin R.letters)} (Z : List (Fin R.letters))
    (C : Matrix (WordIdx R.letterDim H) (WordIdx R.letterDim []) ℂ) :
    Matrix (WordIdx R.letterDim (H ++ Z)) (WordIdx R.letterDim Z) ℂ :=
  Matrix.of fun p q => C (appendEquiv R.letterDim H Z p).1 () *
    if (appendEquiv R.letterDim H Z p).2 = q then 1 else 0

/-- The extension of a product state is the product of the factor and the extended column. -/
theorem stateExt_kron {H : List (Fin R.letters)} (Z : List (Fin R.letters)) (F : Matrix R.Reg R.Reg ℂ)
    (C : Matrix (WordIdx R.letterDim H) (WordIdx R.letterDim []) ℂ) :
    R.stateExt Z (F ⊗ₖ C) = F ⊗ₖ colExt Z C := by
  ext p q
  simp only [stateExt, colExt, Matrix.of_apply, Matrix.kroneckerMap_apply]
  ring

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
