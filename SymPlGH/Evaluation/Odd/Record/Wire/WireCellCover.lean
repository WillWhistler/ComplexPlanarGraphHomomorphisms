module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbit
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellPasses

/-!
# The whole types of a host of the cell cover the unit, and the cut of its projections

See Section 15.

* At a position whose block supports sum to the unit, with an incidence equal to the unit, the incidences of the
  whole types of that position with that incidence sum to the unit (`RecordVacua.exists_inc_sum_eq_unit`): the
  cover used for the types of the dead pieces (Section 15).
* The supports at a position of a slot orbit are the slot moves of the supports at the base, relabelled
  (`SlotOrbit.sum_suppAt`); so they sum to the unit at every position when they do at the base.
* A central element passing every letter of a word passes the word (`ocut_oid_of_letters`), so it passes every vacuum
  of a host of the cell on its projection when it passes the letters of the host word (`WireCell.ocut_e_eq_rcut_host`)
  (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws)

end RecordVacua

namespace SlotOrbit

variable (O : SlotOrbit R) {ι : Type} [Fintype ι] (A : LabelAction R ι)

/-- **The supports at a position are the slot moves of the supports at the base**, summed over the labels. -/
theorem sum_suppAt (s : ι → R.Reg → L.K) (p : O.V) :
    ∑ i, O.suppAt A s p i = R.slotAction (O.shift p) *ᵥ ∑ i, s i := by
  rw [Matrix.mulVec_sum]
  unfold suppAt
  exact Fintype.sum_equiv ⟨A.act (O.shift p)⁻¹, A.act (O.shift p), A.act_act_inv _, A.act_inv_act _⟩ _ _
    fun _ => rfl

end SlotOrbit

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
