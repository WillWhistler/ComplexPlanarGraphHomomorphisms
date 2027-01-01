module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResCupBase
public import SymPlGH.Evaluation.Odd.Record.MergedMovedCups

/-!
# The labelled resolution realized by code cups between the two references (Lemma 13.27 rule 3)

Lemma 13.27 (`d_i = (I_E ⊗ β_i) χ^{-1}` takes a leg on the first side to the second
reference and merges it there), Lemma 15.19.

The code cups of the labelled resolution (`mergedResCupPB`, `SlotResCupBase`) are the moved cups of `MergedMovedCups`
at the places of the lines with no move (`mergedMovedCupPB_lineSlot`: `b = lineSlot D slotOf`, `π = id`). Read with the
labelled resolution as the map they read (`mergedCups_res`), the moved cups give the reading on the second reference
(`mergedCup_frame_two`), the entrywise reading (`mergedCups_entry`), the factorization through the openings
(`mergedResCupPB_factor`) and the realization of the field `res` of `PhysicalClosure` by the single member
(`mergedMemberFrame_res_cups`); at the member frame of a slot resolution these are `slotResCupPB_factor` and
`slotMemberFrame_res_cups`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition PhysicalFrame Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws)

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)

variable (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

include laws typed hslot in
/-- **The labelled resolution of the code legs on the slots, realized by code cups** (the field `res` of
`PhysicalClosure`, Lemma 13.27 rule 3), at the member frame of a slot resolution: one new leg for each slot, of
the sort of the slot, attached to the first reference at the end of its block, the second reference unchanged;
the diagram is the single member `slotResCupPB`: the code cups between the two references, their right ends
merged from the left into the slots of the second frame. -/
theorem mergedMemberFrame_res_cups
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (hact : MergedActionTie D MF slotOf) (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)
    (mem : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
      Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
        (.tensor (.letter (.inl ⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
        (mergedResCupPB D MF slotOf τ₁ τ₂)) :
    PhysHolds (MMF).toPhysical (s := .prod .ref .ref) (t := .prod .ref .ref)
      (RecordCodeLegs.ofSlots D (le_refl _) laws).res :=
  mergedMemberFrame_movedCups D MF slotOf (lineSlot D slotOf) id typed hslot Mem _
    (mergedCups_res D laws MF slotOf typed hslot hmul hact onto)
    (fun w hw => (RecordCodeLegs.ofSlots D (le_refl _) laws).res_off w fun g h =>
      hw fun j => h ▸ ofSlots_resBlock_mem D laws g j) mem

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
