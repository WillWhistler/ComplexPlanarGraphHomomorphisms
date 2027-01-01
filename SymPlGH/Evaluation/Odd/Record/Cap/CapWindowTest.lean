module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue
public import SymPlGH.Evaluation.Odd.Record.GapLaw
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window operator tested against the actions at the member reached

Theorem 15.20 and Lemma 15.23 (with `tr_Y(M_z X) = tr(t^* (1 ⊗ X ⊗ 1) t)`), Lemma 15.17 (the state put
in the gap acts at the member reached; the action is faithful), Lemma 15.24 (the product of the neutral algebra acts
by composition).

For an actual state `x` of `L W R` at a member `i`, the action of the cut `e_k T` of a neutral state of the window, `k`
the member reached through `L`, placed between the identities of `L` and `R`, is read through the gap: composed after
the action of `x` it is the action of the product of `x` with the state `e_i (u_L ⊗ T ⊗ u_R)` of the gap
(`act_comp_gapMap_act`). So the trace of the action of `e_k T` against the bent operator of `act(x)` is the trace of
the action of that product (`trace_act_capsAround_act`), by the duality of the closures (`trace_mul_capsAround`).

The actions of actual states are told apart by these traces (`atUnit_act_eq_smul_of_trace`, positivity of the trace at
the reflections). The trace of the action of a state of `k` put in the gap after the projection onto the pieces is its
counit times the trace of the readers of `L` (`trace_pieceProj_gapMap_act`). Together they give the trace test
(`window_eq_smul_act_of_trace`): when the counit of `x` with `T` in its gap is `μ` times the counit of the gap states of
`B` and `T`, the window operator is `μ tr(e_i Θ_L) / tr(L_k)` times the action of `e_k B`, both being, against every
`e_k T`, the counit of `e_k B · e_k T` times a fixed trace.

The window operator of a cut neutral state is the action of its closures (`window_eq_act_leftCloseW`): the right closure
is the counit of `R` (`closeRight`), the left closure is `Ξ_L`; with the left closures actual along the word
(`leftCloseW_mem_actual`) the trace test applies (`window_eq_smul_act`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The identities around a map on the window, reassociated, are the opened map at the unit.** -/
theorem castM_sandwich_atUnit (l u r : List (Fin R.letters)) (M : R.OMap u u) :
    castM (List.append_assoc l u r).symm (List.append_assoc l u r).symm
        (R.sandwich laws l r (atUnit (R.regAlgebra laws) M)) =
      atUnit (R.regAlgebra laws) (otensor laws (otensor laws (oid laws l) M) (oid laws r)) := by
  rw [← atUnit_otensor_oid_oid laws l r M]
  have h : otensor laws (otensor laws (oid laws l) M) (oid laws r) =
      ocast R (List.append_assoc l u r).symm (List.append_assoc l u r).symm
        (otensor laws (oid laws l) (otensor laws M (oid laws r))) :=
    eq_of_heq ((heq_otensor_assoc _ _ _).trans (heq_ocast _ _ _).symm)
  rw [h, atUnit_ocast]
  rfl

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ### The window operator as the action of the closures -/
/-- **The right closure of a state of `L W R` by the counit of `R`**, a state of `L W`: `(1_{L W} ⊗ u_R^*) x`. -/
def closeRight (Lw W Rw : List (Fin V.pieces)) (x : R.OMap [] (R.jflat V.base (Lw ++ W ++ Rw))) :
    R.OMap [] (R.jflat V.base (Lw ++ W)) :=
  ocast R rfl (congrArg (R.jflat V.base) (List.append_nil (Lw ++ W)))
    (ocomp laws (V.idTensor (W' := []) (Lw ++ W) (oadj laws (RecordDatum.unitState laws V.proj Rw))) x)


end VerificationData

end SymPlGH.Evaluation.Odd.Record
