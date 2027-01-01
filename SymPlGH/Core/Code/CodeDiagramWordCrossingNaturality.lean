module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix

/-!
# Naturality on both words of a code crossing

A natural one-carrier passage gives the carrier equation for the
inverse passage. Taking the ordered products of its blocks extends
that equation through every word. Reversal gives the other
naturality equation with the same seed tests.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CodeDiagramSeed

open CopyPartition
open scoped Matrix Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] (S : CodeDiagramSeed I)

/-- The ordered crossing with both boundary words read on their
concatenated basis coordinates. -/
def crossingMatrix (m n : ℕ) : CodeWordMatrix I (m + n) (n + m) :=
  (wordCrossing S m n).submatrix (Fin.appendEquiv n m).symm (Fin.appendEquiv m n).symm

/-- The entry of the crossing matrix at appended indices `(c ++ d, a ++ b)` is the word crossing of
    `(c, d)` and `(a, b)`. -/
@[simp]
theorem crossingMatrix_append (m n : ℕ)
    (a : CodeWordIndex I m) (b : CodeWordIndex I n)
    (c : CodeWordIndex I n) (d : CodeWordIndex I m) :
    crossingMatrix S m n (Fin.append c d) (Fin.append a b) =
      wordCrossing S m n (c, d) (a, b) := by
  change wordCrossing S m n ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (c, d)))
    ((Fin.appendEquiv m n).symm ((Fin.appendEquiv m n) (a, b))) = _
  simp only [Equiv.symm_apply_apply]

/-- If the exchange is self-adjoint, the adjoint of the crossing matrix of `m` and `n` is the
    crossing matrix of `n` and `m`. -/
theorem crossingMatrix_adjoint (selfAdjoint : S.exchangeᴴ = S.exchange) (m n : ℕ) :
    (crossingMatrix S m n)ᴴ = crossingMatrix S n m := by
  rw [crossingMatrix, crossingMatrix, Matrix.conjTranspose_submatrix, ← wordCrossing_reverse S selfAdjoint]

end SymPlGH.CodeDiagramSeed
