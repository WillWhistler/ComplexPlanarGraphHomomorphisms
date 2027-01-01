module

public import SymPlGH.Even.Direct.DatumSlotFrame
public import SymPlGH.Even.Direct.TwistZstar
public import SymPlGH.Evaluation.Odd.Record.TwistSupportData

/-!
# The slot frame of a record datum

Section 14: in its labelled frame, `S_f`
and `A_(f,c)` lie in `Γ_κ` for every class `κ` of pairs of `C_0`, so `φ_κ` preserves them, read in the slot coordinates;
hence `Φ(L_1, L_2, L_3) ∈ S_f` and `φ_(κ,c')(L_1[i_1], L_2[i_2], L_3[i_3]) = Φ(L_1, L_2, L_3)[φ_(κ,c)(i_1, i_2, i_3)]`.
The slot operations and the closed layouts of this argument are stated on the frame of a set of sorts
(`twistOperation_sortFrame`, `closed_sortFrame`). On the slot frame of all the sorts of a record datum
(`RecordDatum.slotFrame`, the sorts as codes, the global slot number as label):

* `RecordDatum.slotEquiv`, `slotFrame_label`, `slotFrame_label_injective`: the global slots of the frame are the
  slots of the datum, and their labels are distinct;
* `RecordDatum.frameList`: a permutation of the slots of the datum as a permutation of the global slots of the frame;
  `label_frameList_twSlotList`: the labels of the images under a stored list `α_g A_t` are read on the slot block of
  `g`;
* `combine_single`: a tuple read through `![x]` combines to `![op x₁ x₂ x₃]`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record.Direct

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q)

namespace RecordDatum

/-- **The global slots of the slot frame are the slots of the datum.** -/
def slotEquiv : (R.slotFrame hq).Slot ≃ Σ s, Fin (R.slots s) :=
  Equiv.sigmaCongrLeft (β := fun s => Fin (R.slots s)) (Fintype.equivFin R.sorts).symm

/-- The slot equivalence sends a frame slot to its sort and index. -/
theorem slotEquiv_apply (x : (R.slotFrame hq).Slot) : R.slotEquiv hq x = ⟨R.sortOf x.1, x.2⟩ := rfl

end RecordDatum

variable {R hq}
variable {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)} {op : Fin q → Fin q → Fin q → Fin q}

/-- A tuple read through `![x]` combines to `![op x₁ x₂ x₃]`. -/
theorem combine_single (x₁ x₂ x₃ : Fin q) :
    (fun i => op ((![x₁] : Fin 1 → Fin q) i) ((![x₂] : Fin 1 → Fin q) i) ((![x₃] : Fin 1 → Fin q) i)) =
      ![op x₁ x₂ x₃] := by
  funext i
  fin_cases i
  rfl

end SymPlGH.Evaluation.Odd.Record
