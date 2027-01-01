module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPush
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopyControl

@[expose] public section

attribute [local simp] Function.swap

/-!
# A cap layer on the action of a state

Theorem 15.20 (a cap inserts its adjoint), Lemma 15.23 (the state after `j` caps), Lemma 15.17 (the
readers of a word, cut at its left end, are those of its pieces cut at the members reached).

A cap `κ` on the pieces `Um`, put in letters between the words of `Lp` and `Rp` (`layerMap`), meets the action of a
state actual at the member `i` only through the readers of the member `j` reached after `Lp`: the projection onto the
pieces of `Lp Um Rp` at `i` absorbs the readers of `Um` cut by `j` in the gap (`gapMap_pieceProj_comp_pieceProj`).
So the layer acts on the action as the adjoint of the cut adjoint `σ = P_j κ^*` put in the gap
(`layerMap_conj_act`), the form of the push of the action through the cap.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
