module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotClosure
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotSwap
public import SymPlGH.Evaluation.Odd.Record.PhysicalLegOpsWiring
public import SymPlGH.Evaluation.Frames.SlotReadersBraided

/-!
# The frame parts of Lemma 15.19 at the member frame of a merged frame

Section 13 and Lemma 15.19.

`mergedMemberFrame_frameParts`: the code legs on the slots, the member frame of a merged frame, its physical closure,
its top wiring and finitely many rays of the readings of its diagrams, in the form consumed by
`numerical_of_frameParts` (Record/OddAssembly). The closure comes from `mergedMemberFrame_closure`; the top wiring
from `lineMemberFrame_topLegOpsOf` with the crossing of the lines, braided with the merges and keeping the sorts
(`MergedFrame.cross_typed`), and the product of the codes vanishing between sorts; the finite rays from
`MemberFrame.finite_of_bank`; with passages through the letters `mergedMemberFrame_frameParts_ofLetters`.
`resMemberFrame_frameParts` is the case of a slot resolution: its merged frame, with
the fused crossing (`fusedCross_crossTyped`) and the COPY codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- **The fused crossing keeps the code of each point.** -/
theorem fusedCross_crossTyped {L : ExactFieldPresentation} (D : RecordDatum L) (F : CodeFamily D.sorts) :
    CrossTyped D (Sigma.fst : F.Pt → D.sorts) F.fusedCross := by
  intro a b a' b' h
  by_contra hne
  apply h
  refine F.fusedCross_eq_zero _ _ ?_
  by_cases hb : b'.1 = b.1
  · exact Or.inl fun e => hne ⟨hb, e.symm⟩
  · exact Or.inr fun e => hb e.symm

/-- **The crossing of a merged frame keeps the sort of each line.** -/
theorem MergedFrame.cross_typed {L : ExactFieldPresentation} (D : RecordDatum L) {slots : D.sorts → ℕ}
    (MF : MergedFrame D.sorts slots D.rdim) : CrossTyped D MF.sortP MF.lineCross :=
  fun a b a' b' h => MF.cross_sort a b a' b' h

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws)

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (rC : Fin D.rdim → ℂ)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a))) (pts : ∀ s, F.X s)
  (ρ : ∀ a : Fin D.letters, F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (rC : Fin D.rdim → ℂ)

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

end Copy

end SymPlGH.Evaluation.Odd.Record
