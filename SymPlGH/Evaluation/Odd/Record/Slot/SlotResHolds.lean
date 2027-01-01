module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberCoupons
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMulField

/-!
# Maps with legs realized by the compression of the literal map, and the labelled resolution

Lemma 13.27 (the entire list can be read using one variable at each slot; `d_i` takes a
leg on the first side to the second reference and merges it there; the product for all slots is zero for an
impossible list and the single projection for the specified permutation otherwise), Lemma 13.28, Lemma 15.19.

A map with legs is realized in a member frame as soon as, for every attachment of its source, some target
attachment, new legs and reduction are given and the compression `O_tᴴ (T' ⊗ spectators) O_s` of the literal
map by the openings is a member (`MemberFrame.physHolds_of_compression`): the openings are coisometries, so
the opening of the compression is the literal map times the opening of the source.

For the code legs on the slots, the labelled resolution (the field `res` of `PhysicalClosure`) takes one new
leg for each slot, attached to the first reference at the END of its block (`resLegs` moves them to the
front), the second reference unchanged (`slotMemberFrame_res`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Compression

variable {R : RecordDatum L} {q : ℕ} (MF : MemberFrame R q)

namespace MemberFrame

end MemberFrame

end Compression

/-! ## The labelled resolution on the slots -/

/-- The legs of a first block with `W` new legs at its end, followed by a second block: the new legs moved
to the front. -/
def resLegs (p₁ W p₂ : ℕ) : Fin ((p₁ + W) + p₂) ≃ Fin (W + (p₁ + p₂)) :=
  finSumFinEquiv.symm.trans (((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin p₂))).trans
    (((Equiv.sumComm (Fin p₁) (Fin W)).sumCongr (Equiv.refl (Fin p₂))).trans
      ((Equiv.sumAssoc (Fin W) (Fin p₁) (Fin p₂)).trans
        ((Equiv.refl (Fin W)).sumCongr finSumFinEquiv)))).trans finSumFinEquiv)

/-- The sorts at the resolution legs are the appended sorts. -/
theorem resLegs_sorts {σ : Type} {p₁ W p₂ : ℕ} (τ₁ : Fin p₁ → σ) (τr : Fin W → σ) (τ₂ : Fin p₂ → σ)
    (i : Fin ((p₁ + W) + p₂)) :
    Fin.append (Fin.append τ₁ τr) τ₂ i = Fin.append τr (Fin.append τ₁ τ₂) (resLegs p₁ W p₂ i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [resLegs]
    · simp [resLegs]
  · simp [resLegs]

variable (D : RecordDatum L) (laws : D.Laws)

/-- The sorts of the new legs of the labelled resolution: the sort of each slot. -/
abbrev resSorts : Fin D.slotWord.length → D.sorts := fun j => D.slotWord.get j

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
