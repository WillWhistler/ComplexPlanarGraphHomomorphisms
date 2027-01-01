module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberResRevCup
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTerm
public import SymPlGH.Evaluation.Odd.Record.Member.MemberZero
public import SymPlGH.Evaluation.Odd.Record.Member.MemberWordPassage
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReader
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReaderAt
public import SymPlGH.Evaluation.Odd.Record.Member.MemberLegOps
public import SymPlGH.Evaluation.Odd.Record.Member.MemberCross
public import SymPlGH.Evaluation.Odd.Record.Member.MemberFrameOps
public import SymPlGH.Evaluation.Odd.Record.RootScalarAt
public import SymPlGH.Evaluation.Odd.Record.RootScalarTerm
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Evaluation.Odd.Record.ChargedCouponBank
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotComulField

/-!
# The frame parts of Lemma 15.19 at a placement of the member frame

Section 13 and Lemma 15.19.

At a placement of the member frame of a merged frame (`LinePlacement`), every member of the closure is zero or a
member of the bank at the placement (`LinePlacement.ZeroMem`): the generators of `MergedStateMembers` from the
memberships at the placement of the frame unit, product and coproduct, the passages, the reader coactions and the cups
(`mergedStateMembers_of_placement`), the coupons by hypothesis, the adjoints of the product and of the coupons by the
closure of the bank under adjoints. So the frame parts of Lemma 15.19 hold (`mergedFrameParts_of_placement`), and the
scalar assertion at the root holds from the realized pieces of the record terms
(`LinePlacement.rootScalarAt_of_placement`).

At a placement of the codes (`SlotPlacementData`: the codes on their words with isometric charts whose identities,
units, COPY products, coproducts and crossings are members, the letters on their words) the same holds with the
members `zeroMem` (`slotStateMembers_of_placement`, `frameParts_of_placement`, `rootScalarAt_of_placement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame
open scoped Kronecker

/-! ## Members zero or bank members at a placement of the member frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp))

/-- **The members at a placement of the member frame**: zero, or a bank member up to a nonzero factor. -/
abbrev ZeroMem (X Y : Word (BlockLetter D.sorts D.letters)) (M : Mat (lineDim D sortP T) X Y) : Prop :=
  M = 0 ∨ lineBankMem D sortP T Lp.placement X Y M

/-- **The adjoint of a member at a placement, zero or a bank member, is one**, the bank being closed under
adjoints. -/
theorem zeroMem_conjTranspose (adj : Rp.AdjointClosed) {X Y : Word (BlockLetter D.sorts D.letters)}
    {M : Mat (lineDim D sortP T) X Y} (h : Lp.ZeroMem X Y M) : Lp.ZeroMem Y X Mᴴ := by
  rcases h with h | h
  · exact Or.inl (by rw [h, Matrix.conjTranspose_zero])
  · exact Or.inr (lineBankMem_conjTranspose _ adj h)

end LinePlacement

section Merged

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws) {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp)) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)

local notation "MMFz" => mergedMemberFrame D MF slotOf typed hslot Lp.ZeroMem

/-- The placement of the letters of the member frame of a merged frame with the members zero or bank members. -/
def lineZeroPlacement : BankLetters (MMFz).alphabet Rp where
  word := Lp.placement.word
  chart := Lp.placement.chart
  typed := Lp.placement.typed
  iso := Lp.placement.iso
  wire := Lp.placement.wire

/-- The zero placement of a line placement realises every block word as the line placement does. -/
theorem lineZeroPlacement_realize : ∀ X : Word (BlockLetter D.sorts D.letters),
    (lineZeroPlacement D MF Lp slotOf typed hslot).realization.realize X = Lp.placement.realization.realize X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    change Word.tensor _ _ = Word.tensor _ _
    rw [lineZeroPlacement_realize X, lineZeroPlacement_realize Y]

/-- The tuple charts of the zero placement of a line placement agree with those of the line
placement. -/
theorem lineZeroPlacement_tupleChart : ∀ X : Word (BlockLetter D.sorts D.letters),
    HEq ((lineZeroPlacement D MF Lp slotOf typed hslot).tupleChart X) (Lp.placement.tupleChart X)
  | .empty => HEq.rfl
  | .letter _ => HEq.rfl
  | .tensor X Y => orderedProductChart_heq (congrArg len (lineZeroPlacement_realize D MF Lp slotOf typed hslot X))
      (congrArg len (lineZeroPlacement_realize D MF Lp slotOf typed hslot Y))
      (lineZeroPlacement_tupleChart X) (lineZeroPlacement_tupleChart Y)

/-- **A member at the placement is zero or a bank member at the placement with the members zero or bank members.** -/
theorem lineZeroMem_bank {X Y : Word (BlockLetter D.sorts D.letters)} (M : Mat (MMFz).dim X Y) (h : (MMFz).Mem X Y M) :
    M = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ c • M ∈ Rp.currentCodeMapBank
      (shores ((lineZeroPlacement D MF Lp slotOf typed hslot).realization.realize X))
      (shores ((lineZeroPlacement D MF Lp slotOf typed hslot).realization.realize Y))
      (currents ((lineZeroPlacement D MF Lp slotOf typed hslot).realization.realize X))
      (currents ((lineZeroPlacement D MF Lp slotOf typed hslot).realization.realize Y))
      ((lineZeroPlacement D MF Lp slotOf typed hslot).tupleChart X)
      ((lineZeroPlacement D MF Lp slotOf typed hslot).tupleChart Y) := by
  rcases h with h | ⟨c, hc, hM⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, hc, bank_congr_words (lineZeroPlacement_realize D MF Lp slotOf typed hslot X).symm
      (lineZeroPlacement_realize D MF Lp slotOf typed hslot Y).symm
      (lineZeroPlacement_tupleChart D MF Lp slotOf typed hslot X).symm
      (lineZeroPlacement_tupleChart D MF Lp slotOf typed hslot Y).symm hM⟩

variable (ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

include laws in
/-- **The members of the closure at a placement of the member frame of a merged frame** (`MergedStateMembers` with
the members zero or bank members, Section 13): from the memberships at the placement of the frame unit, the frame
product and its adjoint, the passages of the lines through the frame and of the frame and the lines through the
words, the coactions of the readers, the cups of the lines merged into the frame from either side, and the coupons;
the cups weights vanish between sorts and the right merges off the sorts of the lines. -/
theorem mergedStateMembers_of_placement (adj : Rp.AdjointClosed)
    (unitF : vecCol MF.frameUnit ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord)
      (currents (.empty : Word (Letter Rp))) (currents Lp.frameWord) (emptyChart qP) Lp.frameChart)
    (mulF : MF.frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
      (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
      (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
    (comulF : MF.frameMulᴴ ∈ Rp.currentCodeMapBank (shores Lp.frameWord)
      (Fin.append (shores Lp.frameWord) (shores Lp.frameWord)) (currents Lp.frameWord)
      (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) Lp.frameChart
      (orderedProductChart Lp.frameChart Lp.frameChart))
    (lpM : ∀ s, Matrix (MF.T × Lp.LineX s) (Lp.LineX s × MF.T) ℂ)
    (hlp : ∀ s a c, lpM s a c = MF.linePass (Lp.linePt a.2) a.1 (Lp.linePt c.1) c.2)
    (pass : ∀ s, lpM s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores Lp.frameWord))
      (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s)) (currents Lp.frameWord))
      (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) Lp.frameChart) (orderedProductChart Lp.frameChart (Lp.lineChart s)))
    (passL : ∀ w s, Lp.objPassAt (Wp w).linePass s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s))
        (shores (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s))
        (currents (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) (Lp.lettersWordChart MF slotOf typed hslot Lp.ZeroMem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Lp.ZeroMem w) (Lp.lineChart s)))
    (passF : ∀ w, (Wp w).framePass ∈ Rp.currentCodeMapBank
      (Fin.append (shores Lp.frameWord)
        (shores (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (shores (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (shores Lp.frameWord))
      (Fin.append (currents Lp.frameWord)
        (currents (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (currents (Lp.placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (currents Lp.frameWord))
      (orderedProductChart Lp.frameChart (Lp.lettersWordChart MF slotOf typed hslot Lp.ZeroMem w))
      (orderedProductChart (Lp.lettersWordChart MF slotOf typed hslot Lp.ZeroMem w) Lp.frameChart))
    (hδ : ∀ (a : Fin D.letters) (t : Fin (D.readerSys a).w.length),
      (fun (cy : Lp.LineX ((D.readerSys a).w.get t) × Fin (D.letterDim a)) y => ρ a (Lp.linePt cy.1) cy.2 y) ∈
      Rp.currentCodeMapBank (shores (Lp.letterWord a))
        (Fin.append (shores (Lp.lineWord ((D.readerSys a).w.get t))) (shores (Lp.letterWord a)))
        (currents (Lp.letterWord a))
        (Fin.append (currents (Lp.lineWord ((D.readerSys a).w.get t))) (currents (Lp.letterWord a)))
        (Lp.letterChart a) (orderedProductChart (Lp.lineChart ((D.readerSys a).w.get t)) (Lp.letterChart a)))
    (hcupS : ∀ c c', MF.sortP c ≠ MF.sortP c' → MF.cup c c' = 0)
    (stepL : ∀ j, Lp.cupLeftMat MF.cup (fun c => MF.frameLeft (id c) (lineSlot D slotOf j)) (resSorts D j) ∈
      Rp.currentCodeMapBank
        (shores Lp.frameWord) (Fin.append (shores (Lp.lineWord (resSorts D j))) (shores Lp.frameWord))
        (currents Lp.frameWord) (Fin.append (currents (Lp.lineWord (resSorts D j))) (currents Lp.frameWord))
        Lp.frameChart (orderedProductChart (Lp.lineChart (resSorts D j)) Lp.frameChart))
    (hR0 : ∀ j c, MF.sortP c ≠ resSorts D j → MF.frameRight (id c) (lineSlot D slotOf j) = 0)
    (stepR : ∀ j, Lp.cupRightMat MF.cup (fun c => MF.frameRight (id c) (lineSlot D slotOf j)) (resSorts D j) ∈
      Rp.currentCodeMapBank
        (shores Lp.frameWord) (Fin.append (shores Lp.frameWord) (shores (Lp.lineWord (resSorts D j))))
        (currents Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents (Lp.lineWord (resSorts D j))))
        Lp.frameChart (orderedProductChart Lp.frameChart (Lp.lineChart (resSorts D j))))
    (hcoupon : ∀ k : Fin D.signature.coupons,
      Lp.ZeroMem ((MMFz).toPhysical.physWord (.word (D.signature.input k)) ())
        ((MMFz).toPhysical.physWord (.word (D.signature.output k)) ())
        (((MMFz).toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
          (MMFz).toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
            (P := 0) (σ := Attach.sorts (MMFz).toPhysical (s := .word (D.signature.input k)) ())
            (σ' := Attach.sorts (MMFz).toPhysical (s := .word (D.signature.output k)) ())
            (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
            (fun _ => (D.signatureMat k).map L.complexEmbedding) *
          (MMFz).toPhysical.opening (.word (D.signature.input k)) ())) :
    MergedStateMembers D MF slotOf ρ typed hslot Lp.ZeroMem Wp where
  unit := Or.inr (Lp.placement_unit MF.frameUnit unitF)
  comul := Or.inr (Lp.placement_comul MF.frameMul comulF)
  mul := fun τ₁ τ₂ => Or.inr (Lp.placement_mul MF.frameMul mulF lpM MF.linePass hlp pass τ₁ τ₂)
  passage := fun w _ τ => Or.inr (Lp.placement_passage MF slotOf typed hslot Lp.ZeroMem Wp passL passF w τ)
  passageInv := fun w _ τ => Or.inr (Lp.placement_passageInv MF slotOf typed hslot Lp.ZeroMem Wp adj passL passF w τ)
  coupon := hcoupon
  rd := fun a t _ τ => Or.inr (Lp.placement_rdAt MF slotOf typed hslot Lp.ZeroMem _ a (ρ a) (hδ a t) τ)
  res := fun τ₁ τ₂ => Or.inr (Lp.placement_movedCups MF id (lineSlot D slotOf) hcupS stepL τ₁ τ₂)
  resRev := fun τ₁ τ₂ => Or.inr (Lp.placement_movedRevCups MF id (lineSlot D slotOf) hcupS hR0 mulF unitF lpM hlp pass
    stepR τ₁ τ₂)
  mulAdj := fun τ => Or.inr (lineBankMem_conjTranspose _ adj
    (Lp.placement_mul MF.frameMul mulF lpM MF.linePass hlp pass (Fin.elim0 : Fin 0 → D.sorts) τ))
  couponAdj k := by
    have h := Lp.zeroMem_conjTranspose adj (hcoupon k)
    rwa [MemberFrame.couponCompression_adj D (MMFz) laws k] at h

include laws in
/-- **The frame parts of Lemma 15.19 at a placement of the member frame of a merged frame** (Section 13): from the
ties of the datum with the root `ιᴴ w₀`, the passages through the words, the slot action, the members of the closure
zero or bank members at the placement, the root state as a member, the counit, product and crossing of the lines as
members and the finite type of the palette. -/
theorem mergedFrameParts_of_placement (w₀ : MF.T → ℂ) (ties : MergedTies D MF slotOf ρ (MF.ιᴴ *ᵥ w₀))
    (hpass : ∀ (u : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) u).c (y'', r) (r', y)) = (Wp u).pass (y'', r) (r', y))
    (hunit : ∀ u, (Wp u).CableUnitary) (hact : MergedActionTie D MF slotOf)
    (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j) (hw : 0 < D.slotWidth)
    (hmul_sort : ∀ c a b, MF.sortP c ≠ MF.sortP a → MF.lineMul c (a, b) = 0)
    (memState : lineBankMem D MF.sortP MF.T Lp.placement .empty (refEmpty D) (slotStateCol D MF.sortP w₀))
    (mem : MergedStateMembers D MF slotOf ρ typed hslot Lp.ZeroMem Wp)
    (counitL : ∀ s, Lp.lineCounit MF.lineUnit s ∈ Rp.currentCodeMapBank (shores (Lp.lineWord s))
      (shores (.empty : Word (Letter Rp))) (currents (Lp.lineWord s)) (currents (.empty : Word (Letter Rp)))
      (Lp.lineChart s) (emptyChart qP))
    (mulL : ∀ s, Lp.mulAcross MF.lineMul s s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord s))) (shores (Lp.lineWord s))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord s))) (currents (Lp.lineWord s))
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart s)) (Lp.lineChart s))
    (crossL : ∀ s t, Lp.crossAcross MF.lineCross s t t s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.lineWord s)) (shores (Lp.lineWord t)))
      (Fin.append (shores (Lp.lineWord t)) (shores (Lp.lineWord s)))
      (Fin.append (currents (Lp.lineWord s)) (currents (Lp.lineWord t)))
      (Fin.append (currents (Lp.lineWord t)) (currents (Lp.lineWord s)))
      (orderedProductChart (Lp.lineChart s) (Lp.lineChart t)) (orderedProductChart (Lp.lineChart t) (Lp.lineChart s)))
    (typedFT : ∀ X Y : Word (Letter Rp), (actualRays Pr.field.complexEmbedding X Y).Finite) :
    ∃ (q : ℕ) (CL : RecordCodeLegs D laws q) (_ : 0 < q) (PF : PhysicalFrame D q),
      PhysicalClosure PF laws CL ∧ TopWiring PF ∧
        ∀ (s t : Shape D.letters) (a : PF.Attach s) (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite :=
  mergedMemberFrame_frameParts_of_state_zero D laws MF slotOf ρ typed hslot Lp.ZeroMem Wp w₀ ties hpass hunit hact
    (Or.inr memState) mem onto hw hmul_sort (fun τ i => Or.inr (Lp.placement_cross MF.lineCross crossL τ i))
    (fun τ => Or.inr (Lp.placement_merge MF.lineMul mulL τ))
    (fun τ => Or.inr (Lp.placement_counit MF.lineUnit counitL τ))
    (lineZeroPlacement D MF Lp slotOf typed hslot) (lineZeroMem_bank D MF Lp slotOf typed hslot) typedFT

end Merged

section RootLine

variable (C : ComplexRecordData) (Lf : ExactFieldPresentation) (f : ℂ → Lf.K) (conj : Lf.K →+* Lf.K)
  (hf : ∀ z ∈ C.entries, Lf.complexEmbedding (f z) = z)
  (hc : ∀ x, Lf.complexEmbedding (conj x) = starRingEnd ℂ (Lf.complexEmbedding x)) (claws : C.Laws)
  {P : Type} [Fintype P] [DecidableEq P] {sortP : P → (C.lift Lf f conj).sorts} {T : Type} [Fintype T] [DecidableEq T]
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

end RootLine

/-! ## The members at the placement of a code family -/

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws) (F : CodeFamily D.sorts) {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)

/-- **The members at a placement**: zero, or a bank member up to a nonzero factor. -/
abbrev zeroMem (X Y : Word (BlockLetter D.sorts D.letters))
    (T : Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X Y) : Prop :=
  T = 0 ∨ bankMem D F sort (S.placement sort) X Y T

local notation "MFz" => resMemberFrame D F R full slotOf typed hslot (zeroMem D F sort S)

/-- The placement of the letters of the member frame with the members zero or bank members. -/
def zeroPlacement : BankLetters (MFz).alphabet Rp where
  word := (S.placement sort).word
  chart := (S.placement sort).chart
  typed := (S.placement sort).typed
  iso := (S.placement sort).iso
  wire := (S.placement sort).wire

/-- The zero placement of a slot placement realises every block word as the slot placement does. -/
theorem zeroPlacement_realize : ∀ X : Word (BlockLetter D.sorts D.letters),
    (zeroPlacement D F sort S R full slotOf typed hslot).realization.realize X =
      (S.placement sort).realization.realize X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    change Word.tensor _ _ = Word.tensor _ _
    rw [zeroPlacement_realize X, zeroPlacement_realize Y]

/-- The tuple charts of the zero placement of a slot placement agree with those of the slot
placement. -/
theorem zeroPlacement_tupleChart : ∀ X : Word (BlockLetter D.sorts D.letters),
    HEq ((zeroPlacement D F sort S R full slotOf typed hslot).tupleChart X) ((S.placement sort).tupleChart X)
  | .empty => HEq.rfl
  | .letter _ => HEq.rfl
  | .tensor X Y => orderedProductChart_heq (congrArg len (zeroPlacement_realize D F sort S R full slotOf typed hslot X))
      (congrArg len (zeroPlacement_realize D F sort S R full slotOf typed hslot Y))
      (zeroPlacement_tupleChart X) (zeroPlacement_tupleChart Y)

/-- Every member of the zero member frame is zero or a nonzero multiple of a member of the current
code map bank at the realised words. -/
theorem zeroMem_bank {X Y : Word (BlockLetter D.sorts D.letters)} (T : Mat (MFz).dim X Y) (h : (MFz).Mem X Y T) :
    T = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ c • T ∈ Rp.currentCodeMapBank
      (shores ((zeroPlacement D F sort S R full slotOf typed hslot).realization.realize X))
      (shores ((zeroPlacement D F sort S R full slotOf typed hslot).realization.realize Y))
      (currents ((zeroPlacement D F sort S R full slotOf typed hslot).realization.realize X))
      (currents ((zeroPlacement D F sort S R full slotOf typed hslot).realization.realize Y))
      ((zeroPlacement D F sort S R full slotOf typed hslot).tupleChart X)
      ((zeroPlacement D F sort S R full slotOf typed hslot).tupleChart Y) := by
  rcases h with h | ⟨c, hc, hT⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, hc, bank_congr_words (zeroPlacement_realize D F sort S R full slotOf typed hslot X).symm
      (zeroPlacement_realize D F sort S R full slotOf typed hslot Y).symm
      (zeroPlacement_tupleChart D F sort S R full slotOf typed hslot X).symm
      (zeroPlacement_tupleChart D F sort S R full slotOf typed hslot Y).symm hT⟩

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

/-- **The adjoint of a member at a placement is a member**, the bank being closed under adjoints. -/
theorem bankMem_conjTranspose (adj : Rp.AdjointClosed) {pl : BankLetters (slotDimAlphabet D F sort) Rp}
    {X Y : Word (BlockLetter D.sorts D.letters)} {T : Mat (slotDim D F sort) X Y}
    (h : bankMem D F sort pl X Y T) : bankMem D F sort pl Y X Tᴴ :=
  lineBankMem_conjTranspose pl adj h

/-- **The adjoint of a member at a placement, zero or a bank member, is one.** -/
theorem zeroMem_conjTranspose (adj : Rp.AdjointClosed) {X Y : Word (BlockLetter D.sorts D.letters)}
    {T : Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X Y}
    (h : zeroMem D F sort S X Y T) : zeroMem D F sort S Y X Tᴴ :=
  (S.toLine sort).zeroMem_conjTranspose adj h

include laws mul cross unitC comul adj hP hδ hρ in
/-- **The members of the closure at a placement** (`SlotStateMembers` with the members zero or bank members), given
the coupons. -/
theorem slotStateMembers_of_placement
    (hcoupon : ∀ k : Fin D.signature.coupons,
      zeroMem D F sort S ((MFz).toPhysical.physWord (.word (D.signature.input k)) ())
        ((MFz).toPhysical.physWord (.word (D.signature.output k)) ())
        (((MFz).toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
          (MFz).toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
            (P := 0) (σ := Attach.sorts (MFz).toPhysical (s := .word (D.signature.input k)) ())
            (σ' := Attach.sorts (MFz).toPhysical (s := .word (D.signature.output k)) ())
            (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
            (fun _ => (D.signatureMat k).map L.complexEmbedding) *
          (MFz).toPhysical.opening (.word (D.signature.input k)) ())) :
    SlotStateMembers D F R full slotOf typed hslot (zeroMem D F sort S) P ρ where
  unit := Or.inr (S.placement_unit sort unitC)
  comul := Or.inr (S.placement_comul sort comul cross)
  mul := fun τ₁ τ₂ => Or.inr (S.placement_mul sort cross adj mul τ₁ τ₂)
  passage := fun w _ τ => Or.inr (S.placement_passage sort R full slotOf typed hslot _ P hP w τ)
  passageInv := fun w _ τ => Or.inr (S.placement_passageInv sort R full slotOf typed hslot _ P hP adj w τ)
  coupon := hcoupon
  rd := fun a t _ τ => Or.inr (S.placement_rdAt sort R full slotOf typed hslot _ _ a (ρ a) (hδ a t) τ)
  res := fun τ₁ τ₂ => Or.inr (S.placement_res sort mul cross unitC comul slotOf hρ τ₁ τ₂)
  resRev := fun τ₁ τ₂ => Or.inr (S.placement_resRev sort mul cross unitC comul adj slotOf hρ τ₁ τ₂)
  mulAdj := fun τ => Or.inr (bankMem_conjTranspose D F sort adj (S.placement_mul sort cross adj mul Fin.elim0 τ))
  couponAdj := fun k => by
    have h := zeroMem_conjTranspose D F sort S adj (hcoupon k)
    rwa [MemberFrame.couponCompression_adj D (MFz) laws k] at h

section Root

variable (C : ComplexRecordData) (Lf : ExactFieldPresentation) (f : ℂ → Lf.K) (conj : Lf.K →+* Lf.K)
  (hf : ∀ z ∈ C.entries, Lf.complexEmbedding (f z) = z)
  (hc : ∀ x, Lf.complexEmbedding (conj x) = starRingEnd ℂ (Lf.complexEmbedding x)) (claws : C.Laws)

variable (Fc : CodeFamily (C.lift Lf f conj).sorts) {nc : ℕ} (sortc : Fin (nc + 2) → (C.lift Lf f conj).sorts)
  (Sc : SlotPlacementData (C.lift Lf f conj) Fc (Rp := Rp)) (Rc : Fc.SlotResolution sortc (C.lift Lf f conj).rdim)
  (fullc : ∀ s, Fc.slotCount sortc s = Fintype.card (Fc.X s))
  (slotOfc : Fin (C.lift Lf f conj).slotWidth → Fin (nc + 2))

end Root

section OuterCodes

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D₀ : FramedProductData P₀ R₀} {period : ℕ}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D₀ period)}
  (charts : DoubleHadamardCharts D₀.presentation pair.rightSupport pair.leftSupport)

/-- **The class chart of an outer code vanishes off the typed pins** (the field `codeTyped` of `SlotPlacementData`
at the outer codes). -/
theorem outerCodeChart_typed (s : Bool) (z : Fin 1 → Fin q ⊕ Fin q)
    (hz : ¬ ∀ j, shoreSide (z j) = shores (outerCodeWord D₀ period s) j) (x) : outerCodeChart charts s z x = 0 := by
  cases s
  · change (physicalPinChart (shorePinEmbedding (q := q) false) * charts.left.classInclusion) z x = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [pinChart_untyped false z hz i, zero_mul]
  · change (physicalPinChart (shorePinEmbedding (q := q) true) * charts.right.classInclusion) z x = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [pinChart_untyped true z hz i, zero_mul]

end OuterCodes

end SymPlGH.Evaluation.Odd.Record
