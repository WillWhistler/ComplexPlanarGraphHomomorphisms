module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceLetterMaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# Refined reader pieces of a record datum and their bent Grams (Section 15)

See Section 15.

`ReaderPieces laws` refines the readers of the slots of every letter: pieces `Pc a` over the reader slots
(`slot`), each a matrix on the opened coordinates of the letter commuting with the left multiplications, right linear
through the reference passage of the letter, self-adjoint and idempotent, the pieces orthogonal, and the pieces over a
slot summing to its word reader (`fibre`). `ReaderPieces.CountsAt β` asks for the left and right cut traces
`β tr (L_P L_z)`, `β tr (L_Q L_z)` of every piece; `ReaderPieces.GramsAt β` for the bent Grams of every piece and its
genuine mate; the counts give the Grams (`ReaderPieces.grams_of_counts`). Each reader of a slot is the sum of the maps
of its pieces (`ReaderPieces.oreader_eq_sum`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Refined reader pieces** of a record datum (Lemma 15.17). -/
structure ReaderPieces where
  Pc : Fin R.letters → Type
  [fintypePc : ∀ a, Fintype (Pc a)]
  [decEqPc : ∀ a, DecidableEq (Pc a)]
  /-- The reader slot under a piece. -/
  slot : ∀ a, Pc a → Fin (R.readerCount a)
  /-- The matrix of a piece on the opened coordinates of its letter. -/
  M : ∀ a, Pc a → Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K
  left : ∀ a p x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K)) * M a p =
    M a p * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K))
  right : ∀ a p, RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [a])
    (wordPassage (R.refPassage laws) [a]) (M a p)
  herm : ∀ a p, R.adj (M a p) = M a p
  orth : ∀ a p p', M a p * M a p' = if p = p' then M a p else 0
  /-- The pieces over a slot sum to its word reader. -/
  fibre : ∀ a i, ∑ p ∈ Finset.univ.filter (fun p => slot a p = i), M a p = R.wordReader a i

attribute [instance] ReaderPieces.fintypePc ReaderPieces.decEqPc

namespace ReaderPieces

variable {laws} (Pcs : R.ReaderPieces laws)

/-- The opened map of a piece. -/
abbrev omap (a : Fin R.letters) (p : Pcs.Pc a) : R.OMap [a] [a] := oletter laws a (Pcs.M a p)

/-- **The dimension counts of the pieces** (Lemma 15.17). -/
def CountsAt (β : L.K) : Prop :=
  ∀ a (p : Pcs.Pc a),
    (∃ P : R.Reg → L.K, R.IsCentralIdem P ∧ ∀ z, R.IsCentral z →
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (Pcs.omap a p))) =
        β * Matrix.trace (R.leftMul P * R.leftMul z)) ∧
    (∃ Q : R.Reg → L.K, R.IsCentralIdem Q ∧ ∀ z, R.IsCentral z →
      Matrix.trace (atUnit (R.regAlgebra laws) (rcut laws z (Pcs.omap a p))) =
        β * Matrix.trace (R.leftMul Q * R.leftMul z))

end ReaderPieces

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
