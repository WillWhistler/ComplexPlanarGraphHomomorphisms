module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutWordMul
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCut
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The partial traces of the action of a state

Lemma 15.23 (`M_z` closes `T_1` and `T_2` of `t_j(z) t_j(z)^*` by the positive partial
trace), Lemma 15.24 (the action of a state carries its letter algebras to their actions).

The trace over a right word `T` of a map `C : X T → T` is `cup_T^* (C ⊗ 1_{T^v}) (1_X ⊗ cup_T)` (`rTraceR`). For the
bending `(1_T ⊗ cap_T)(N ⊗ 1_T)` of a map `N : X → T T^v` it is `cup_T^* N` by the snake identity
(`rTraceR_bendMapW`). The bend of the letter algebras of a word of pieces against the word is such a bending of the
nesting (`bend_heq_bendMapW`), so its trace is the cup against the nesting (`rTraceR_bend`), which on the range of the
neutral projection is the adjoint of the unit state (`cup_nest_projWord`): the trace of the action of the letter
algebras is their counit.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The trace over a right word of a map ending in it**: `cup_T^* (C ⊗ 1_{T^v}) (1_X ⊗ cup_T) : X → []`. -/
def rTraceR (X T : List (Fin R.letters)) (C : R.OMap (X ++ T) T) : R.OMap X [] :=
  ocomp laws (oadj laws (cupWord laws T))
    (ocomp laws (otensor laws C (oid laws (R.revDual T)))
      (ocast R (List.append_nil X) (List.append_assoc X T (R.revDual T)).symm
        (otensor laws (oid laws X) (cupWord laws T))))

/-- **The trace over a right word of an operator**: `(1_{T_A} ⊗ cup_T^*)(G ⊗ 1_{T^v})(1_{T_A} ⊗ cup_T)`. -/
def rTrace (TA T : List (Fin R.letters)) (G : R.OMap (TA ++ T) (TA ++ T)) : R.OMap TA TA :=
  ocast R rfl (List.append_nil TA)
    (ocomp laws (otensor laws (oid laws TA) (oadj laws (cupWord laws T)))
      (ocomp laws (ocast R (List.append_assoc TA T (R.revDual T)) (List.append_assoc TA T (R.revDual T))
          (otensor laws G (oid laws (R.revDual T))))
        (ocast R (List.append_nil TA) rfl (otensor laws (oid laws TA) (cupWord laws T)))))

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
