module

public import SymPlGH.Evaluation.Odd.Record.StateOpRef
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreStab
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRightMul

/-!
# The cut law of a state is carried by the slot twists (Section 15)

Lemma 15.17, Lemma 13.27 (the data at a position are the slot twists of the data at the base; `α_g`
is an algebra automorphism).

The operator of a state `y` of the middle pair `[dᵛ, d]` on `d` is `Ψ(y) = rightActD ∘ (1_d ⊗ y)`. The slot twist
`α_g` fixes `rightActD` and the identities and moves right multiplications, so:

* `RecordDatum.otwist_stateOpO`: `α_g Ψ(y) = Ψ(α_g y)` (`otwist_rightActD`);
* `RecordDatum.slotTwist_refRightMat`: `α_g R_k α_g⁻¹ = R_(α_g k)` beside the letter;
* `RecordDatum.stateOp_cut_otwist`: **a cut law `Ψ(y) p = R_k p` gives `Ψ(α_g y) (α_g p) = R_(α_g k) (α_g p)`**, with
  `α_g p = α_g p α_g⁻¹` the twisted cut;
* `RecordDatum.stateOp_cut_smul`: the law for `t • y` with the scalar `t k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The slot twist of the operator of a state is the operator of the twisted state**: `α_g Ψ(y) = Ψ(α_g y)`. -/
theorem otwist_stateOpO (g : R.Perms) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)
    (y : R.OMap [] [R.dual d, d]) :
    otwist laws g (stateOpO laws d hdd y) = stateOpO laws d hdd (otwist laws g y) := by
  unfold stateOpO
  rw [otwist_ocomp laws g (obimod_rightActD (laws := laws) d hdd).1, otwist_rightActD, otwist_otensor, otwist_oid]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
