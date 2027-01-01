module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResHolds

/-!
# The labelled reversed resolution in the member frame of a merged frame

Lemma 13.27 (`d_i = (I_E ⊗ β_i) χ^{-1}` takes a leg on the first side to the second
reference and merges it there), Lemma 15.23 (a slot edge reversed by the new gap uses its inverse
twist), Lemma 15.19.

The field `resRev` of `PhysicalClosure` for the code legs on the slots: `Π_{g⁻¹}` read on the block of `g`, with the
same new legs as the labelled resolution (one per slot, at the end of the block of the first reference), when the
compressions of the labelled reversed resolution by the openings are members (`mergedMemberFrame_resRev`; at a slot
resolution `slotMemberFrame_resRev`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws)
section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

end Copy

end SymPlGH.Evaluation.Odd.Record
