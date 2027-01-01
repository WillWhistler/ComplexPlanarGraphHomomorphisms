module

public import SymPlGH.Evaluation.Odd.Record.InsertPass
public import SymPlGH.Evaluation.Odd.Record.InsertDensity
/-!
# The projections at two components pass an inserted state

Lemma 15.17 (the projection onto a piece is its reader, cut by the
component), Lemma 13.27 (a reader before an inserted state with label `g` moves
from slot `i` to slot `g(i)`; the inserted map moves the free coefficient by the slot twist),
Lemma 15.17 and Theorem 15.20.

The projection before the insertion is read at the component `z`, the projection after it at
`z' = α_g z`. Each is given by its value at the unit: the cut by its component times the product of
the selecting readers of its word (`IsPieceProjAt`). For a state `X` twisted by `α_g`, right-linear,
the projection onto `g(Wl) Um Wr` at `z'` after the insertion `1_l ⊗ X ⊗ 1_r` absorbs the projection
onto `Wl Wr` at `z` before it, on both sides (`insertOp_pass_left_move`, `insertOp_pass_right_move`),
and the compressed density after the insertion at `z'` is `insertDensityAt` of the compressed density
before it at `z` (`densOn_insertOp_move`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

variable (R) in
/-- The cut by a central element `z` on the coordinates of a word. -/
abbrev cutAt (z : R.Reg → L.K) (w : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K :=
  R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
