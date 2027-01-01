module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyPositionData
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyWordCup
public import SymPlGH.Decision.Spaces.Pair.LetterActionStar
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutTwist
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax

/-!
# The `*`-law of a state of the middle pair from its self-adjoint operator, and its slot twists (Section 15)

Lemma 15.17 (the right action of the lifted opposite is a
`*`-action), Lemma 13.27 (the slot twists are algebra automorphisms passing the letters; `α_g` unitary).

* `RecordDatum.star_of_oadj_stateOpO`: **a bimodule state of the middle pair whose operator `Ψ(y)` is self-adjoint obeys
  the `*`-law** (the converse of `oadj_stateOpO_of_star`): the starred right action is the adjoint of the right action;
* `RecordDatum.oadj_stateOpO_otwist`: `Ψ(α_g y)† = α_g (Ψ(y)†)`;
* `RecordDatum.oadj_stateOpO_twist_smul`: a self-adjoint `Ψ(y)` gives a self-adjoint `Ψ(α_g (t • y))` for `t` fixed by
  the conjugation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.Decision.Spaces.Pair
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A state with a self-adjoint operator obeys the `*`-law.** -/
theorem star_of_oadj_stateOpO {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {y : R.OMap [] [R.dual d, d]} (hy : R.OBimod laws y)
    (h : oadj laws (stateOpO laws d hdd y) = stateOpO laws d hdd y) :
    letI := P
    elementActRStar (wordDagger laws) (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y) =
      elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y) := by
  let _i := P
  have hB := obimod_stateOpO (laws := laws) hdd hy
  have e : elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y) = wordRd laws (stateOpO laws d hdd y) :=
    elementActR_eq_wordRd hdd P hε hy
  rw [elementActRStar_eq_midStar, elementActR_midStar, e, ← wordRd_oadj laws hB, h]

/-- **The adjoint of the operator of a twisted state is the twisted adjoint.** -/
theorem oadj_stateOpO_otwist (g : R.Perms) {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (y : R.OMap [] [R.dual d, d]) :
    oadj laws (stateOpO laws d hdd (otwist laws g y)) = otwist laws g (oadj laws (stateOpO laws d hdd y)) := by
  rw [← otwist_stateOpO, otwist_oadj]

/-- **A self-adjoint operator stays self-adjoint after a real multiple and a slot twist of its state.** -/
theorem oadj_stateOpO_twist_smul (g : R.Perms) {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) (t : L.K)
    (ht : R.conj t = t) (y : R.OMap [] [R.dual d, d]) (h : oadj laws (stateOpO laws d hdd y) = stateOpO laws d hdd y) :
    oadj laws (stateOpO laws d hdd (otwist laws g (t • y))) = stateOpO laws d hdd (otwist laws g (t • y)) := by
  rw [oadj_stateOpO_otwist, stateOpO_smul, oadj_smul, ht, h, ← stateOpO_smul, otwist_stateOpO]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
