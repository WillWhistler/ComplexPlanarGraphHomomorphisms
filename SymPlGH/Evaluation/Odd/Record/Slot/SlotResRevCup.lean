module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResRevCupBase
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResCup

/-!
# The labelled reversed resolution realized by code cups (Lemma 13.27, Lemma 15.23)

Lemma 13.27, Theorem 13.16 (the product of two references with their blocks: the frame product, the
first block passing the second reference by code crossings), Lemma 15.23.

The code cups of the labelled reversed resolution (`mergedResRevCupPB`, `SlotResRevCupBase`) are the moved reversed
cups of `MergedMovedCups` at the places of the lines with no move (`mergedMovedRevCupPB_lineSlot`:
`b = lineSlot D slotOf`, `π = id`). Read with the labelled reversed resolution as the map they read
(`mergedCups_resRev`, from `MergedFrame.cups_fwd` and `mergedTests_resRev`), the moved cups give the state of the
cups (`mergedRevCupState_col`), the reading on the first reference (`mergedRevCup_frame_one`), the entrywise reading
(`mergedRevCups_entry`), the factorization through the openings (`mergedResRevCupPB_factor`) and the realization of
the field `resRev` of `PhysicalClosure` by the single member (`mergedMemberFrame_resRev_cups`); at the member frame of
a slot resolution these are `slotResRevCupPB_factor` and `slotMemberFrame_resRev_cups`.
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
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s)

variable (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

include laws typed hslot in
/-- **The code cups read the labelled reversed resolution**: the code cups between the right merges into the first
frame at the places of the lines and the left merges of the new lines into the second frame at the places of their
leg values `u` are `resRev u` (Lemma 13.27 rule 3, `MergedFrame.cups_fwd`, `mergedTests_resRev`). -/
theorem mergedCups_resRev (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (hact : MergedActionTie D MF slotOf) (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)
    (u : TypedLegs (slotLegs D) (resSorts D)) :
    ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.zFwd c (lineSlot D slotOf) ⊗ₖ MF.leftFwd c' (legSlots D slotOf (resSorts D) u)) =
      ((RecordCodeLegs.ofSlots D (le_refl _) laws).resRev u.1).map L.complexEmbedding := by
  rw [MF.cups_fwd]
  exact mergedTests_resRev D laws MF slotOf typed hslot onto hmul hact u

include laws typed hslot in
/-- **The labelled reversed resolution of the code legs on the slots, realized by code cups** (the field `resRev` of
`PhysicalClosure`, Lemma 13.27, Lemma 15.23), at the member frame of a slot resolution: one new leg for each slot,
of the sort of the slot, attached to the SECOND reference at the front of its block; the diagram is the single member
`slotResRevCupPB`: nested code cups between the two references, the right ends passing the cable of the second
reference to become its first lines, the left ends merged into a frame unit multiplied into the first reference from
its right. -/
theorem mergedMemberFrame_resRev_cups
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (hact : MergedActionTie D MF slotOf) (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)
    (mem : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
      Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
        (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩)))
        (mergedResRevCupPB D MF slotOf τ₁ τ₂)) :
    PhysHolds (MMF).toPhysical (s := .prod .ref .ref) (t := .prod .ref .ref)
      (RecordCodeLegs.ofSlots D (le_refl _) laws).resRev :=
  mergedMemberFrame_movedRevCups D MF slotOf (lineSlot D slotOf) id typed hslot Mem _
    (mergedCups_resRev D laws MF slotOf typed hslot hmul hact onto)
    (fun w hw => (RecordCodeLegs.ofSlots D (le_refl _) laws).resRev_off w fun g h =>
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
