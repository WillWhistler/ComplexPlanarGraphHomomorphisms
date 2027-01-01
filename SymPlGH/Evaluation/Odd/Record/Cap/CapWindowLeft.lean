module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowTraces

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left closure of the action of a state

Lemma 15.23 (`M_z` closes `T_1` of `t_j(z) t_j(z)^*` by the positive partial trace,
the reference passed across `T_1`), Lemma 15.24 (the action of a state: the dual letter of
each piece bent back past the later letter algebras and capped).

The left closure of a letter `a` of an operator `G` on `a X` is `(cap_a ⊗ 1_X)(1_{a^v} ⊗ G)(cap_a^* ⊗ 1_X)` (`lTr1`);
on a word it is taken letter by letter, the innermost letter first (`lTr`). Through wires it moves to the state of
the wires (`lTr1_wire`): for `D : a → a W` and `C : W X → X`, the closure of `(1_a ⊗ C)(D ⊗ 1_X)` is
`C (lTrS D ⊗ 1_X)`, `lTrS D = (cap_a ⊗ 1_W)(1_{a^v} ⊗ D) cap_a^*`. The action of a state `x` of `H_a H_I` is of that
form, with `C` the action map of `H_I` and `D = (1_a ⊗ Γ_a)(x ⊗ 1_a)`, `Γ_a` the dual letter of `a` bent back past
`H_I` and capped (`act_cons_wire`), so the left closure of the action of `x` on its first letter is the action of
the state `Ξ_a x = lTrS D` of `H_I` (`lTr1_act`), and on a word the action of the iterated closures (`lTr_act`).

The left closure reaches the member at the right end of the letter through the passage of the reference, while the
counit of the letter algebra reads every block in place; the text gets the agreement of the two traces of a morphism
from the physical letters being objects of its verification category (Section 14). `LeftClosureActual` states
the form of it used here: the left closure of the first letter of a state actual at a member is actual at the member
reached through the letter.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The left closure of one letter**: `(cap_a ⊗ 1_X)(1_{a^v} ⊗ G)(cap_a^* ⊗ 1_X)` for an operator `G` on `a X`. -/
def lTr1 (a : Fin R.letters) (X : List (Fin R.letters)) (G : R.OMap (a :: X) (a :: X)) : R.OMap X X :=
  ocomp laws (otensor laws (ocap laws a) (oid laws X) : R.OMap ([R.dual a, a] ++ X) ([] ++ X))
    (ocomp laws (otensor laws (oid laws [R.dual a]) G : R.OMap ([R.dual a] ++ (a :: X)) ([R.dual a] ++ (a :: X)))
      (otensor laws (oadj laws (ocap laws a)) (oid laws X) : R.OMap ([] ++ X) ([R.dual a, a] ++ X)))

/-- **The left closure of a word**, letter by letter, the innermost letter first. -/
def lTr : ∀ (TA T : List (Fin R.letters)), R.OMap (TA ++ T) (TA ++ T) → R.OMap T T
  | [], _, G => G
  | a :: TA, T, G => lTr TA T (lTr1 laws a (TA ++ T) G)

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
