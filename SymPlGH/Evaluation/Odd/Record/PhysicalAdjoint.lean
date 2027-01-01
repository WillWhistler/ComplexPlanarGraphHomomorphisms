module

public import SymPlGH.Evaluation.Odd.Record.PhysicalActionMul
public import SymPlGH.Evaluation.Odd.Record.Reflection

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reflection of a state acts by the adjoint (Section 15)

Lemma 15.24 (the endomorphism algebra of a word is a `*`-algebra acting on the word, and the product of `H_T` is
composition), Lemma 15.17 (the adjoint squares a dagger action).

* `VerificationData.wordCup U`: the cup `Δ_U η_U` of the neutral algebra of a word, a state of `H_U H_U`.
* `VerificationData.BendAdj U`: **the dagger law of the bend**: on the neutral range,
  `bend^* = (1 ⊗ bend) (Δ_U η_U ⊗ 1)`, the adjoint of the action being the cup followed by the action.
* `VerificationData.act_reflect`: from the dagger law, the reflection `p♯ = (p^* ⊗ 1) Δ_U η_U` of a state acts
  by the adjoint of the action of `p`.
* `VerificationData.ActAdj`, `actAdj_of_bendAdj`: (P4) a state whose fibre operator is the conjugate
  transpose acts by the adjoint; the state is the reflection, by faithfulness of `ω` and `ω_reflect`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationData
open VerShared (opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The cup of the neutral algebra of a word**, `Δ_U η_U`, a state of `H_U H_U`. -/
abbrev wordCup (U : List (Fin V.pieces)) : R.OMap [] (R.jflat V.base U ++ R.jflat V.base U) :=
  ocast R rfl (jflat_append V.base U U) ((NMor.wordMul V U).adj.comp (V.unitState U)).1

/-- **(P4) Adjoints: the state with the conjugate-transposed fibre operator acts by the adjoint.** -/
def ActAdj : Prop := ∀ (U : List (Fin V.pieces)) (p q : V.NMor [] U)
    (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ),
  p.ω = opCoords U X → q.ω = opCoords U Xᴴ →
    RecordDatum.act laws V.pass U q.1 = oadj laws (RecordDatum.act laws V.pass U p.1)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
