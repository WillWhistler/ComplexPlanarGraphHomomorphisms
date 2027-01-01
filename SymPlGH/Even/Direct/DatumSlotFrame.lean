module

public import SymPlGH.Even.Direct.RecordDomain
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegs

/-!
# The slot frame of a record datum

Lemma 13.27 (`G = ∏_c S_{q_c}` permutes all slots), Lemma 14.36 (slot images of lists
commute with the operations), and Lemma 13.27 (one leg per slot, valued in the slot image).

The codes of the slot frame of a record datum are the sorts of its slots in a fixed enumeration; the positions of a sort
are its slots, read as labels through the global number of the slot among the slots of all sorts
(`RecordDatum.slotFrame`), as on the slot legs of the datum (`RecordDatum.slotBlock`, `RecordDatum.readerBlock`). Slot
permutations of the datum are slot lists of the frame (`RecordDatum.toSlotList`, a homomorphism). When four slot
permutations commute with a slot operation (the action graphs of Lemma 14.36), the slot block of the fourth is the
coordinatewise combination of the slot blocks of the first three (`RecordDatum.slotBlock_combine`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q)

namespace RecordDatum

/-- The sort of a code of the slot frame. -/
def sortOf (c : Fin (Fintype.card R.sorts)) : R.sorts := (Fintype.equivFin R.sorts).symm c

/-- The code of a sort. -/
def codeOf (s : R.sorts) : Fin (Fintype.card R.sorts) := Fintype.equivFin R.sorts s

/-- **The slot frame of a record datum** (Lemma 13.27): the codes are the sorts, the positions of a sort its
slots, a position read as the global number of its slot. -/
def slotFrame : SlotFrame q where
  codes := Fintype.card R.sorts
  size c := R.slots (R.sortOf c)
  embed c i := Fin.castLE hq (R.globalSlot ⟨R.sortOf c, i⟩)
  embed_injective c i j h := by
    have e := R.globalSlot_injective (Fin.castLE_injective hq h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

variable {R hq} {op : Fin q → Fin q → Fin q → Fin q}

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
