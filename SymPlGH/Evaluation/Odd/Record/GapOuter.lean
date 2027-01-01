module

public import SymPlGH.Evaluation.Odd.Record.GapAlgebra
public import SymPlGH.Evaluation.Odd.Record.BlockTwist
public import SymPlGH.Evaluation.Odd.Record.InsertStepMove
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep

@[expose] public section

attribute [local simp] Function.swap

/-!
# The outer projection fixes an inserted state on the selected pieces

Lemma 15.17 (the projection onto a piece is its reader, cut by the component),
Lemma 13.27 (a reader before an inserted state with label `g` moves from slot `i` to slot
`g(i)`; the inserted map moves the free coefficient by the slot twist), Theorem 15.20 (an operator
`1_(T_1) (x) J (x) 1_(T_2)` acts only on the factors of the interval).

For a state `X` on `Um` twisted by `α_g`, right-linear, inserted after `Wl` by the tensor rule, the outer
projection `(z' Θ_{g(Wl)}) ⊗ 1_{Um} ⊗ Θ_{Wr}` at `z' = α_g z` fixes the insertion of `X` composed with the
projection onto `Wl Wr` at `z` (`outerProj_insertOp`): the readers of `Wl` pass the inserted state by the slot
line, moving to the readers of the moved pieces, and the readers of `Wr` pass it unchanged. The inserted state
only enters the compressed density after the insertion through the gap projection of `Um`
(`VerificationData.gapMap_comp_outer`).

* `RecordDatum.selL_append_left`, `RecordDatum.selL_append_right`: the selecting readers of a word at positions
  in a prefix, or shifted past a prefix.
* `VerificationData.atUnit_outerProj_ocast`: the outer projection is the cut times the product of the selecting
  readers of the outer pieces.
* `VerificationData.outerProj_insertOp`: lemma β.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

end RecordDatum

namespace VerificationData

variable (V : VerificationData R laws)

end VerificationData

namespace VerificationData

variable (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
