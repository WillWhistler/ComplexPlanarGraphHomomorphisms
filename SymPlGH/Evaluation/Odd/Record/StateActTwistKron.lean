module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedSideRColumns
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReadings
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners

/-!
# The action of a state through a twisted map, in Kronecker form (Lemma 13.27)

Lemma 13.27 (the data at a position are the slot twists of the data at the base).

The action of a state `c` through the twist of a map `F` by a slot permutation `g` is the twist of the action of the
state twisted back, `c ↦ otwist g⁻¹ c`, through `F`; so a Kronecker form `∑_i B_i ⊗ P_i` of the action at the base
gives the Kronecker form `∑_i α_g B_i α_g⁻¹ ⊗ P_i` at the position (`RecordDatum.unitValC_stateActO_otwist_kron`):
the letter parts are unchanged and the reference parts are conjugated by the slot action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The action of a state through a twisted map is the twist of the action of the twisted-back state.** -/
theorem stateActO_otwist (g : R.Perms) {H x : List (Fin R.letters)} {c : R.OMap [] H} (hc : R.LeftLinear c)
    {F : R.OMap (H ++ x) x} (hF : R.LeftLinear F) :
    stateActO laws c (otwist laws g F) = otwist laws g (stateActO laws (otwist laws g⁻¹ c) F) := by
  unfold stateActO
  rw [otwist_ocomp laws g hF, otwist_otensor, otwist_oid, otwist_otwist_inv laws g hc]

/-- **The Kronecker form of the action of a state through a twisted map** (Lemma 13.27): from
`U(stateActO (otwist g⁻¹ c) F) = ∑_i B_i ⊗ P_i`, `U(stateActO c (otwist g F)) = ∑_i α_g B_i α_g⁻¹ ⊗ P_i`. -/
theorem unitValC_stateActO_otwist_kron (g : R.Perms) {H x : List (Fin R.letters)} {c : R.OMap [] H}
    (hc : R.LeftLinear c) {F : R.OMap (H ++ x) x} (hF : R.LeftLinear F) {ι : Type} [Fintype ι]
    (Bm : ι → Matrix R.Reg R.Reg ℂ) (Pm : ι → Matrix (WordIdx R.letterDim x) (WordIdx R.letterDim x) ℂ)
    (hU : R.unitValC laws (stateActO laws (otwist laws g⁻¹ c) F) = ∑ i, Bm i ⊗ₖ Pm i) :
    R.unitValC laws (stateActO laws c (otwist laws g F)) =
      ∑ i, ((R.slotAction g).map L.complexEmbedding * Bm i * (R.slotAction g⁻¹).map L.complexEmbedding) ⊗ₖ Pm i := by
  rw [stateActO_otwist g hc hF]
  exact unitValC_otwist_kron g _ Bm Pm hU

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
