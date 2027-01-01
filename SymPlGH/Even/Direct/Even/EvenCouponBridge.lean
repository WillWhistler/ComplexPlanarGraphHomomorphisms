module

public import SymPlGH.Even.Direct.Even.EvenMemberPlacement
public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberCompress
public import SymPlGH.Evaluation.Odd.Record.BendingDatumMatrices
public import SymPlGH.Evaluation.Odd.Record.Member.MemberZero

/-!
# Coupons between words of letters as members of the member frame

Theorem 13.16 and Lemmas 13.19, 13.25, 13.27, 13.28 and 14.35.

At a placement of the member frame of a record datum, a map between two words of letters that is a bank member at the
charts of the words (the ordered products of the letter charts, `SlotPlacementData.wordCh`) is, compressed by the
openings of the two words, a member of the member frame (`SlotPlacementData.bankMem_word_of_mem`). This is the converse
of `SlotPlacementData.shapeMem_word_of_bankMem`, and it gives the coupons of the physical closure from their bank
memberships.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))
  (R : F.SlotResolution sort D.rdim) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  (slotOf : Fin D.slotWidth → Fin (n + 2)) (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s)
  (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)

namespace SlotPlacementData

/-- **A bank member between two words of letters is a member of the member frame** (Lemma 14.35): its compression by
the openings of the two words. -/
theorem bankMem_word_of_mem {u v : List (Fin D.letters)}
    (T : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) ℂ)
    (h : T ∈ Rp.currentCodeMapBank (shores (S.wordW u)) (shores (S.wordW v)) (currents (S.wordW u))
      (currents (S.wordW v)) (S.wordCh u) (S.wordCh v)) :
    bankMem D F sort (S.placement sort)
      ((resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.physWord (.word u) ())
      ((resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.physWord (.word v) ())
      (((resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.opening (.word v) ())ᴴ *
        (resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.withSpectators (s := .word u) (t := .word v)
          (P := 0) (σ := Attach.sorts (resMemberFrame D F R full slotOf typed hslot Mem).toPhysical (s := .word u) ())
          (σ' := Attach.sorts (resMemberFrame D F R full slotOf typed hslot Mem).toPhysical (s := .word v) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm)) (fun _ => T) *
        (resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.opening (.word u) ()) := by
  refine ⟨1, one_ne_zero, ?_⟩
  have r1 := bank_congr_words (S.realize_lettersWord sort R full slotOf typed hslot Mem u).symm
    (S.realize_lettersWord sort R full slotOf typed hslot Mem v).symm
    (S.lettersWordChart_heq sort R full slotOf typed hslot Mem u).symm
    (S.lettersWordChart_heq sort R full slotOf typed hslot Mem v).symm h
  have r2 := Rp.currentCodeMapBank_recastCuts r1 rfl rfl rfl rfl rfl rfl
    ((resMemberFrame D F R full slotOf typed hslot Mem).wordIdxEquiv u)
    ((resMemberFrame D F R full slotOf typed hslot Mem).wordIdxEquiv v)
    (A' := (S.placement sort).tupleChart ((resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.lettersWord u))
    (B' := (S.placement sort).tupleChart ((resMemberFrame D F R full slotOf typed hslot Mem).toPhysical.lettersWord v))
    (by ext z x; exact congrArg _ (Equiv.symm_apply_apply _ x))
    (by ext z x; exact congrArg _ (Equiv.symm_apply_apply _ x))
  refine (congrArg (· ∈ _) ?_).mp r2
  ext y x
  rw [one_smul]
  exact ((MemberFrame.compression_word_apply (resMemberFrame D F R full slotOf typed hslot Mem) u v T y x)).symm

/-- Membership at the charts of words of letters, transported along equal words. -/
theorem mem_wordCh_of_heq {u v u' v' : List (Fin D.letters)} (hu : u = u') (hv : v = v')
    {T : Matrix (WordIdx D.letterDim v) (WordIdx D.letterDim u) L.K}
    {T' : Matrix (WordIdx D.letterDim v') (WordIdx D.letterDim u') L.K} (h : HEq T T')
    (hT' : T'.map L.complexEmbedding ∈ Rp.currentCodeMapBank (shores (S.wordW u')) (shores (S.wordW v'))
      (currents (S.wordW u')) (currents (S.wordW v')) (S.wordCh u') (S.wordCh v')) :
    T.map L.complexEmbedding ∈ Rp.currentCodeMapBank (shores (S.wordW u)) (shores (S.wordW v))
      (currents (S.wordW u)) (currents (S.wordW v)) (S.wordCh u) (S.wordCh v) := by
  subst hu hv
  cases h
  exact hT'

/-- **The coupons, cups and caps of a datum are zero or members of the member frame** Lemmas 13.28 and 14.35: from the
bank memberships of the coupons, cups and caps at the charts of their words of letters. -/
theorem couponsZeroMem_of
    (hcpn : ∀ k : Fin D.coupons, D.coupon k = 0 ∨ (D.coupon k).map L.complexEmbedding ∈ Rp.currentCodeMapBank
      (shores (S.wordW (D.couponIn k))) (shores (S.wordW (D.couponOut k))) (currents (S.wordW (D.couponIn k)))
      (currents (S.wordW (D.couponOut k))) (S.wordCh (D.couponIn k)) (S.wordCh (D.couponOut k)))
    (hcup : ∀ a, (D.cup a).map L.complexEmbedding ∈ Rp.currentCodeMapBank (shores (S.wordW []))
      (shores (S.wordW [a, D.dual a])) (currents (S.wordW [])) (currents (S.wordW [a, D.dual a]))
      (S.wordCh []) (S.wordCh [a, D.dual a]))
    (hcap : ∀ a, (D.cap a).map L.complexEmbedding ∈ Rp.currentCodeMapBank (shores (S.wordW [D.dual a, a]))
      (shores (S.wordW [])) (currents (S.wordW [D.dual a, a])) (currents (S.wordW []))
      (S.wordCh [D.dual a, a]) (S.wordCh [])) :
    CouponsZeroMem D F sort S R full slotOf typed hslot := by
  intro k
  by_cases h1 : k.val < D.coupons
  · have eIn : D.signature.input k = D.couponIn ⟨k.val, h1⟩ := by simp [RecordDatum.signature, h1]
    have eOut : D.signature.output k = D.couponOut ⟨k.val, h1⟩ := by simp [RecordDatum.signature, h1]
    rcases hcpn ⟨k.val, h1⟩ with h0 | hm
    · left
      refine coupon_zero D F R full slotOf typed hslot (zeroMem D F sort S) k ?_
      have hh := RecordDatum.signatureMat_heq_coupon D k h1
      rw [h0] at hh
      exact eq_of_heq (hh.trans (by rw [eIn, eOut]))
    · right
      exact S.bankMem_word_of_mem sort R full slotOf typed hslot (zeroMem D F sort S) _
        (S.mem_wordCh_of_heq eIn eOut (RecordDatum.signatureMat_heq_coupon D k h1) hm)
  · by_cases h2 : k.val < D.coupons + D.letters
    · set a : Fin D.letters := ⟨k.val - D.coupons, by omega⟩
      have eIn : D.signature.input k = [] := by simp [RecordDatum.signature, h1, h2]
      have eOut : D.signature.output k = [a, D.dual a] := by simp [RecordDatum.signature, h1, h2, a]
      right
      exact S.bankMem_word_of_mem sort R full slotOf typed hslot (zeroMem D F sort S) _
        (S.mem_wordCh_of_heq eIn eOut (RecordDatum.signatureMat_heq_cup D k h1 h2) (hcup a))
    · set a : Fin D.letters := ⟨k.val - D.coupons - D.letters, by
        have := k.2; simp only [RecordDatum.signature] at this; omega⟩
      have eIn : D.signature.input k = [D.dual a, a] := by simp [RecordDatum.signature, h1, h2, a]
      have eOut : D.signature.output k = [] := by simp [RecordDatum.signature, h1, h2]
      right
      exact S.bankMem_word_of_mem sort R full slotOf typed hslot (zeroMem D F sort S) _
        (S.mem_wordCh_of_heq eIn eOut (RecordDatum.signatureMat_heq_cap D k h1 h2) (hcap a))

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
