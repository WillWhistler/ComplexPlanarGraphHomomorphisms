module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberWordPassage
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootReal
public import SymPlGH.Evaluation.Odd.Record.Member.MemberFrameOps
public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberCompress

/-!
# Members on words of letters as members between shapes, and the actual elements at a placement of the codes

Section 13 (the members of the frame at the palette), Lemma 15.17 (an element is
actual when a nonzero multiple of it is an actual state), Theorem 15.22.

* The actual elements of a compressed frame algebra at a frame chart are the compressions `ιᴴ w` of frame states that
  are members up to a nonzero factor at the chart (`frameStateActOf`). At a placement of the member frame
  (`LinePlacement`) these are the actual elements of the placement (`LinePlacement.frameAct_iff_stateAct`), members on
  the reference with the empty block.
* At a placement of the member frame of a merged frame, a word of letters is realized on the concatenated words of its
  letters (`LinePlacement.realize_lettersWord`), with the chart of the shape of the word read on the coordinates of the
  word (`LinePlacement.lettersWordChart_heq`); so a member of the bank member frame between two words of letters, the
  compression of a matrix `T` by the openings of the words, is a member between the two word shapes
  (`LinePlacement.shapeMem_word_of_bankMem`): the form of the coupons that the realization of the record terms takes.

At a placement of the codes (`SlotPlacementData`) the actual elements are those of the frame cable of the codes
(`frameStateAct`, a statement about the placement of the codes only), and the statements above are instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Frame

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}

/-- **The actual elements of a compressed frame algebra at a frame chart** (Lemmas 13.28 and 15.17): the compressions
`ιᴴ w` of frame states `w` that are members up to a nonzero factor at the frame chart. -/
def frameStateActOf (frameWord : Word (Letter Rp)) (frameChart : Matrix (Fin (len frameWord) → Fin qP ⊕ Fin qP) T ℂ)
    (ι : Matrix T (Fin k) ℂ) (z : Fin k → ℂ) : Prop :=
  ∃ w : T → ℂ, (Matrix.of fun t (_ : Unit) => w t : Matrix T Unit ℂ) ∈
      Rp.ScaledMem (shores (.empty : Word (Letter Rp))) (shores frameWord) (currents (.empty : Word (Letter Rp)))
        (currents frameWord) (emptyChart qP) frameChart ∧
    z = ιᴴ *ᵥ w

end Frame

section Codes

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)

/-- **The actual elements of the compressed frame algebra at a placement of the codes** (for Lemma 14.32): the
compressions `ιᴴ w` of frame states `w` that are members up to a nonzero factor at the frame cable of the codes. -/
def frameStateAct (codeWord : σ → Word (Letter Rp))
    (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin qP ⊕ Fin qP) (F.X s) ℂ) (z : Fin k → ℂ) : Prop :=
  ∃ w : F.Tup sort → ℂ, (Matrix.of fun t (_ : Unit) => w t : Matrix (F.Tup sort) Unit ℂ) ∈
      Rp.ScaledMem (shores (.empty : Word (Letter Rp))) (shores (frameCableWord fun i => codeWord (sort i)))
        (currents (.empty : Word (Letter Rp))) (currents (frameCableWord fun i => codeWord (sort i))) (emptyChart qP)
        (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) ∧
    z = R.ιᴴ *ᵥ w

end Codes

/-! ## The actual elements at a placement of the member frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp))

/-- **A frame state that is a member up to a nonzero factor at the frame chart is a member on the reference with the
empty block.** -/
theorem bankMem_slotStateCol {w : T → ℂ}
    (h : (Matrix.of fun t (_ : Unit) => w t : Matrix T Unit ℂ) ∈ Rp.ScaledMem
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart) :
    lineBankMem D sortP T Lp.placement .empty (refEmpty D) (slotStateCol D sortP w) := by
  obtain ⟨c, hc, hb⟩ := h
  have bm := Lp.bankMem_toEmptyBlock hb
  have bm' := lineBankMem_smul Lp.placement c⁻¹ (inv_ne_zero hc) bm
  refine (congrArg (lineBankMem D sortP T Lp.placement _ _) ?_).mp bm'
  ext i u
  change c⁻¹ * (c * w (Lp.emptyEquiv i)) = w (Lp.emptyEquiv i)
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **The actual elements at a placement of the member frame are those of its frame chart.** -/
theorem frameAct_iff_stateAct {k : ℕ} (ι : Matrix T (Fin k) ℂ) (z : Fin k → ℂ) :
    lineFrameAct Lp.placement ι z ↔ frameStateActOf Lp.frameWord Lp.frameChart ι z := by
  constructor
  · rintro ⟨w, ⟨c, hc, hb⟩, rfl⟩
    refine ⟨w, ⟨c, hc, ?_⟩, rfl⟩
    have r := Rp.currentCodeMapBank_recastCuts (u' := shores (.empty : Word (Letter Rp)))
      (v' := shores Lp.frameWord) (p' := currents (.empty : Word (Letter Rp)))
      (q' := currents Lp.frameWord) (A' := emptyChart qP) (B' := Lp.frameChart) hb rfl rfl rfl
      Lp.shores_blockWord_empty rfl Lp.currents_blockWord_empty
      (Equiv.refl Unit) Lp.emptyEquiv.symm rfl
      (by
        rw [show Lp.placement.tupleChart (refEmpty D) = Lp.blockChart (Fin.elim0 : Fin 0 → D.sorts) from rfl,
          blockChart_empty]
        ext z t
        change Lp.frameChart (z ∘ Fin.cast rfl) (Lp.emptyEquiv (Lp.emptyEquiv.symm t)) = Lp.frameChart z t
        rw [Equiv.apply_symm_apply]
        rfl)
    refine (congrArg (· ∈ _) ?_).mp r
    ext t u
    change c * w (Lp.emptyEquiv (Lp.emptyEquiv.symm t)) = c * w t
    rw [Equiv.apply_symm_apply]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, Lp.bankMem_slotStateCol hw, rfl⟩

end LinePlacement

/-! ## Members on words of letters at a placement of the member frame of a merged frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- **A word of letters of the member frame is realized on the concatenated words of its letters.** -/
theorem realize_lettersWord : ∀ w : List (Fin D.letters),
    Lp.placement.realization.realize ((MMF).toPhysical.lettersWord w) = Lp.wordW w
  | [] => rfl
  | a :: w => congrArg (Word.tensor (Lp.letterWord a)) (realize_lettersWord w)

/-- **The chart of a word of letters is the chart of the word shape.** -/
theorem lettersWordChart_heq : ∀ w : List (Fin D.letters),
    HEq (Lp.lettersWordChart MF slotOf typed hslot Mem w) (Lp.wordCh w)
  | [] => HEq.rfl
  | a :: w => by
    rw [lettersWordChart_cons]
    exact orderedProductChart_heq rfl (congrArg len (Lp.realize_lettersWord MF slotOf typed hslot Mem w))
      HEq.rfl (lettersWordChart_heq w)

/-- **A member between two words of letters is a member between the two word shapes** (Section 13): the
compression of `T` by the openings of the words, a member of the bank member frame, gives `T` as a member up to a
nonzero factor at the charts of the word shapes. -/
theorem shapeMem_word_of_bankMem {u v : List (Fin D.letters)}
    (Tm : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) ℂ)
    (h : lineBankMem D MF.sortP MF.T Lp.placement ((MMF).toPhysical.physWord (.word u) ())
      ((MMF).toPhysical.physWord (.word v) ())
      (((MMF).toPhysical.opening (.word v) ())ᴴ *
        (MMF).toPhysical.withSpectators (s := .word u) (t := .word v)
          (P := 0) (σ := Attach.sorts (MMF).toPhysical (s := .word u) ())
          (σ' := Attach.sorts (MMF).toPhysical (s := .word v) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm)) (fun _ => Tm) *
        (MMF).toPhysical.opening (.word u) ())) :
    Lp.ShapeMem (.word u) (.word v) Tm := by
  right
  obtain ⟨c, hc, hb⟩ := h
  refine ⟨c, hc, ?_⟩
  have r := Rp.currentCodeMapBank_recastCuts hb rfl rfl rfl rfl rfl rfl
    ((MMF).wordIdxEquiv u).symm ((MMF).wordIdxEquiv v).symm
    (A' := Lp.lettersWordChart MF slotOf typed hslot Mem u)
    (B' := Lp.lettersWordChart MF slotOf typed hslot Mem v) rfl rfl
  have r2 := bank_congr_words (Lp.realize_lettersWord MF slotOf typed hslot Mem u)
    (Lp.realize_lettersWord MF slotOf typed hslot Mem v)
    (Lp.lettersWordChart_heq MF slotOf typed hslot Mem u)
    (Lp.lettersWordChart_heq MF slotOf typed hslot Mem v) r
  refine (congrArg (· ∈ _) ?_).mp r2
  ext y x
  refine congrArg (c * ·) ((MemberFrame.compression_word_apply (MMF) u v Tm _ _).trans ?_)
  exact congrArg₂ Tm (Equiv.apply_symm_apply _ y) (Equiv.apply_symm_apply _ x)

end LinePlacement

/-! ## At a placement of the codes -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))

namespace SlotPlacementData

/-- **A frame state that is a member up to a nonzero factor at the frame cable is a member on the reference with the
empty block.** -/
theorem bankMem_slotStateCol {w : F.Tup sort → ℂ}
    (h : (Matrix.of fun t (_ : Unit) => w t : Matrix (F.Tup sort) Unit ℂ) ∈ Rp.ScaledMem
      (shores (.empty : Word (Letter Rp))) (shores (S.frameWord sort)) (currents (.empty : Word (Letter Rp)))
      (currents (S.frameWord sort)) (emptyChart qP) (S.frameChart sort)) :
    bankMem D F sort (S.placement sort) .empty (refEmpty D) (slotStateCol D (Sigma.fst : F.Pt → D.sorts) w) :=
  (S.toLine sort).bankMem_slotStateCol h

variable (R : F.SlotResolution sort D.rdim) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  (slotOf : Fin D.slotWidth → Fin (n + 2)) (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s)
  (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)

/-- **A word of letters of the member frame is realized on the concatenated words of its letters.** -/
theorem realize_lettersWord : ∀ w : List (Fin D.letters),
    (S.placement sort).realization.realize
      ((resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.lettersWord w) = S.wordW w :=
  fun w => (S.toLine sort).realize_lettersWord (R.toMergedFrame full) slotOf typed hslot Mem w

/-- **The chart of a word of letters is the chart of the word shape.** -/
theorem lettersWordChart_heq : ∀ w : List (Fin D.letters),
    HEq (S.lettersWordChart sort R full slotOf typed hslot Mem w) (S.wordCh w) :=
  fun w => (S.toLine sort).lettersWordChart_heq (R.toMergedFrame full) slotOf typed hslot Mem w

/-- **A member between two words of letters is a member between the two word shapes** (Section 13): the
compression of `T` by the openings of the words, a member of the bank member frame, gives `T` as a member up to a
nonzero factor at the charts of the word shapes. -/
theorem shapeMem_word_of_bankMem {u v : List (Fin D.letters)}
    (T : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) ℂ)
    (h : bankMem D F sort (S.placement sort)
      ((resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.physWord (.word u) ())
      ((resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.physWord (.word v) ())
      (((resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.opening (.word v) ())ᴴ *
        (resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.withSpectators (s := .word u) (t := .word v)
          (P := 0) (σ := Attach.sorts (resMemberFrame D F R full slotOf typed hslot Mem).toPhysical (s := .word u) ())
          (σ' := Attach.sorts (resMemberFrame D F R full slotOf typed hslot Mem).toPhysical (s := .word v) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm)) (fun _ => T) *
        (resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.opening (.word u) ())) :
    S.ShapeMem sort (.word u) (.word v) T :=
  (S.toLine sort).shapeMem_word_of_bankMem (R.toMergedFrame full) slotOf typed hslot Mem T h

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
