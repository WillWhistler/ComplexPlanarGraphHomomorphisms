module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberAssembly

/-!
# The physical frame of a member frame on the slot legs

Section 13 and Lemma 15.19. The frame parts of the member frame of a slot
resolution, stated with the code legs and the physical frame they are built from: the slot legs
(`RecordCodeLegs.ofSlots`, leg values the global slot numbers) and the physical frame of the member frame
(`resMemberFrame_slotParts_of_state_zero`, `slotParts_of_placement`). On these legs the block of a label is its
slot images, as the layout of the record domain reads them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Zero

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws) (F : CodeFamily D.sorts) {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a))) (pts : ∀ s, F.X s)
  (ρ : ∀ a : Fin D.letters, F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

include pts in
/-- **The frame parts of Lemma 15.19, the root a compressed frame state, the members zero or bank members**
(Section 13): as `resMemberFrame_frameParts_of_state_zero`, on the slot legs and the physical frame of the member
frame, with every member zero or a bank member up to a nonzero
factor. -/
theorem resMemberFrame_slotParts_of_state_zero (w : F.Tup sort → ℂ)
    (ties : SlotTies D F R full slotOf P ρ (R.ιᴴ *ᵥ w))
    (hact : SlotActionTie D F R slotOf)
    (memState : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotStateCol D (Sigma.fst : F.Pt → D.sorts) w))
    (mem : SlotStateMembers D F R full slotOf typed hslot Mem P ρ)
    (onto : ∀ j, ∃ u, u ∈ slotLegs D (sort j) ∧ slotOf u = j)
    (memCross : ∀ {q : ℕ} (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)),
      Mem (.letter (.inl ⟨q + 2, τ⟩)) (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
        (slotPBMat D (Sigma.fst : F.Pt → D.sorts) (τ ∘ Equiv.swap i.castSucc i.succ) τ
          (slotCrossMat D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) F.fusedCross τ i)))
    (memMerge : ∀ {p : ℕ} (τ : Fin (p + 1) → D.sorts),
      Mem (.letter (.inl ⟨p + 2, Fin.snoc τ (τ (Fin.last p))⟩)) (.letter (.inl ⟨p + 1, τ⟩))
        (slotPBMat D (Sigma.fst : F.Pt → D.sorts) τ (Fin.snoc τ (τ (Fin.last p)))
          (slotMergeMat D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)))
    (memCounit : ∀ {p : ℕ} (τ : Fin (p + 1) → D.sorts),
      Mem (.letter (.inl ⟨p + 1, τ⟩)) (.letter (.inl ⟨p, Fin.init τ⟩))
        (slotPBMat D (Sigma.fst : F.Pt → D.sorts) (Fin.init τ) τ
          (slotCounitMat D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)))
    {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (pl : BankLetters (MF).alphabet Rp)
    (bank : ∀ {X Y : Word (BlockLetter D.sorts D.letters)} (T : Mat (MF).dim X Y), (MF).Mem X Y T →
      T = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ c • T ∈ Rp.currentCodeMapBank (shores (pl.realization.realize X))
        (shores (pl.realization.realize Y)) (currents (pl.realization.realize X))
        (currents (pl.realization.realize Y)) (pl.tupleChart X) (pl.tupleChart Y))
    (typedFT : ∀ X Y : Word (Letter Rp), (actualRays Pr.field.complexEmbedding X Y).Finite) :
    PhysicalClosure (MF).toPhysical laws (RecordCodeLegs.ofSlots D (le_refl _) laws) ∧ TopWiring (MF).toPhysical ∧
      ∀ (s t : Shape D.letters) (a : (MF).toPhysical.Attach s) (b : (MF).toPhysical.Attach t),
        (projectiveRay ℂ '' Set.range
          ((MF).toPhysical.B.read' : Diagram (MF).toPhysical.B.Gen ((MF).toPhysical.physWord s a)
            ((MF).toPhysical.physWord t b) → _)).Finite := by
  exact ⟨resMemberFrame_closure_of_state D laws F R full slotOf typed hslot Mem P pts ρ w ties hact onto memState mem,
    topWiring_of_legOps (slotMemberFrame_topLegOps D (R.slotReaders full) (Sigma.fst : F.Pt → D.sorts) sort
      slotOf R.ι F.fusedCross R.iso (fun _ _ h => R.slotRight_eq_zero h) hslot typed Mem
      (R.slotReaders_braided full) (fusedCross_crossTyped D F) onto memCross memMerge memCounit),
    (MF).finite_of_bank_or_zero pl bank typedFT⟩

end Zero

section Placement

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws) (F : CodeFamily D.sorts) {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)


local notation "MFz" => resMemberFrame D F R full slotOf typed hslot (zeroMem D F sort S)

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (comul : ∀ s, copyMatrix (F.X s) ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (currents (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s)))
    (S.codeChart s) (orderedProductChart (S.codeChart s) (S.codeChart s)))
  (adj : Rp.AdjointClosed)
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))
  (hP : ∀ a s, (P a).pass s ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
    (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
    (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))
  (ρ : ∀ a : Fin D.letters, F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (hδ : ∀ (a : Fin D.letters) (t : Fin (D.readerSys a).w.length),
    (fun (cy : F.X ((D.readerSys a).w.get t) × Fin (D.letterDim a)) y => ρ a ⟨(D.readerSys a).w.get t, cy.1⟩ cy.2 y) ∈
    Rp.currentCodeMapBank (shores (S.letterWord a))
      (Fin.append (shores (S.codeWord ((D.readerSys a).w.get t))) (shores (S.letterWord a)))
      (currents (S.letterWord a))
      (Fin.append (currents (S.codeWord ((D.readerSys a).w.get t))) (currents (S.letterWord a))) (S.letterChart a)
      (orderedProductChart (S.codeChart ((D.readerSys a).w.get t)) (S.letterChart a)))
  (hρ : ∀ j, sort (lineSlot D slotOf j) = resSorts D j)


include mul cross unitC comul adj hP hδ hρ in
/-- **The frame parts of Lemma 15.19 at a placement of the member frame** (Section 13): from the ties of the datum,
the slot actions, the memberships of the codes, the passages and coactions of the codes through the letters, the
coupons zero or members, the root state as a member and the finite type of the palette. -/
theorem slotParts_of_placement (pts : ∀ s, F.X s) (w₀ : F.Tup sort → ℂ)
    (ties : SlotTies D F R full slotOf P ρ (R.ιᴴ *ᵥ w₀)) (hact : SlotActionTie D F R slotOf)
    (onto : ∀ j, ∃ u, u ∈ slotLegs D (sort j) ∧ slotOf u = j)
    (memState : bankMem D F sort (S.placement sort) .empty (refEmpty D) (slotStateCol D (Sigma.fst : F.Pt → D.sorts)
      w₀))
    (counit : ∀ s, (unitColumn (F.X s))ᴴ ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
      (shores (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (currents (.empty : Word (Letter Rp)))
      (S.codeChart s) (emptyChart qP))
    (hcoupon : ∀ k : Fin D.signature.coupons,
      zeroMem D F sort S ((MFz).toPhysical.physWord (.word (D.signature.input k)) ())
        ((MFz).toPhysical.physWord (.word (D.signature.output k)) ())
        (((MFz).toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
          (MFz).toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
            (P := 0) (σ := Attach.sorts (MFz).toPhysical (s := .word (D.signature.input k)) ())
            (σ' := Attach.sorts (MFz).toPhysical (s := .word (D.signature.output k)) ())
            (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
            (fun _ => (D.signatureMat k).map L.complexEmbedding) *
          (MFz).toPhysical.opening (.word (D.signature.input k)) ()))
    (typedFT : ∀ X Y : Word (Letter Rp), (actualRays Pr.field.complexEmbedding X Y).Finite) :
    PhysicalClosure (MFz).toPhysical laws (RecordCodeLegs.ofSlots D (le_refl _) laws) ∧ TopWiring (MFz).toPhysical ∧
      ∀ (s t : Shape D.letters) (a : (MFz).toPhysical.Attach s) (b : (MFz).toPhysical.Attach t),
        (projectiveRay ℂ '' Set.range
          ((MFz).toPhysical.B.read' : Diagram (MFz).toPhysical.B.Gen ((MFz).toPhysical.physWord s a)
            ((MFz).toPhysical.physWord t b) → _)).Finite :=
  resMemberFrame_slotParts_of_state_zero D laws F R full slotOf typed hslot (zeroMem D F sort S) P pts ρ w₀ ties
    hact (Or.inr memState)
    (slotStateMembers_of_placement D laws F sort S R full slotOf typed hslot mul cross unitC comul adj P hP ρ hδ hρ
      hcoupon)
    onto (fun τ i => Or.inr (S.placement_cross sort cross τ i)) (fun τ => Or.inr (S.placement_merge sort mul τ))
    (fun τ => Or.inr (S.placement_counit sort counit τ)) (zeroPlacement D F sort S R full slotOf typed hslot)
    (zeroMem_bank D F sort S R full slotOf typed hslot) typedFT


end Placement

end SymPlGH.Evaluation.Odd.Record
