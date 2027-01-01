module

public import SymPlGH.Evaluation.Odd.Record.PhysicalMemberFrame

/-!
# Fields without legs realized by the compression of the literal map

Lemma 13.25 (an arbitrary coupon f : Y → V has the unique bimodule completion; the stored
maps), Lemma 13.19 (one actual tensor at the boundary of the frame), Lemma 15.19.

A map without legs is realized in a member frame as soon as, for every attachment of its source, the
compression `O_tᴴ (T ⊗ spectators) O_s` of the literal map by the openings is a member
(`MemberFrame.physHolds_const_of_compression`): its opening is the literal map times the opening of the
source, the openings being coisometries. For a coupon, a cup or a cap of the letters both openings are
the charts of the letter words, read through identity charts, and the compression is the coupon itself
read on the physical coordinates of the words (`MemberFrame.coupon_of_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (MF : MemberFrame R q)

namespace MemberFrame

/-- **A map without legs whose compression is a member** is realized. -/
theorem physHolds_const_of_compression {s t : Shape R.letters}
    {T : Matrix (Shape.Idx R.Reg R.letterDim t) (Shape.Idx R.Reg R.letterDim s) L.K}
    (h : ∀ a : MF.toPhysical.Attach s, ∃ (b : MF.toPhysical.Attach t)
      (hb : Attach.legs MF.toPhysical b = Attach.legs MF.toPhysical a),
      (∀ i, Attach.sorts MF.toPhysical b i = Attach.sorts MF.toPhysical a (Fin.cast hb i)) ∧
      MF.Mem _ _ ((MF.toPhysical.opening t b)ᴴ * MF.toPhysical.withSpectators (P := 0)
        (σ := Attach.sorts MF.toPhysical a) (σ' := Attach.sorts MF.toPhysical b)
        (finCongr (hb.trans (Nat.zero_add _).symm)) (fun _ => T.map L.complexEmbedding) *
        MF.toPhysical.opening s a)) :
    PhysHolds MF.toPhysical (m := 0) fun _ => T := by
  refine MF.physHolds_const_of_mem fun a => ?_
  obtain ⟨b, hb, hsort, hmem⟩ := h a
  refine ⟨b, hb, _, 1, hmem, one_ne_zero, hsort, ?_⟩
  rw [one_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, MF.toPhysical.opening_coiso, Matrix.one_mul]
  rfl

/-- **The coupons, cups and caps of the letters** (the field `coupon` of `PhysicalClosure`), when each,
read on the physical coordinates of its letter words, is a member. -/
theorem coupon_of_mem (k : Fin R.signature.coupons)
    (mem : MF.Mem (MF.toPhysical.physWord (.word (R.signature.input k)) ())
      (MF.toPhysical.physWord (.word (R.signature.output k)) ())
      ((MF.toPhysical.opening (.word (R.signature.output k)) ())ᴴ *
        MF.toPhysical.withSpectators (s := .word (R.signature.input k)) (t := .word (R.signature.output k))
          (P := 0) (σ := Attach.sorts MF.toPhysical (s := .word (R.signature.input k)) ())
          (σ' := Attach.sorts MF.toPhysical (s := .word (R.signature.output k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (R.signatureMat k).map L.complexEmbedding) *
        MF.toPhysical.opening (.word (R.signature.input k)) ())) :
    PhysHolds MF.toPhysical (m := 0) (s := .word (R.signature.input k))
      (t := .word (R.signature.output k)) fun _ => R.signatureMat k :=
  MF.physHolds_const_of_compression fun () => ⟨(), rfl, fun i => i.elim0, mem⟩

end MemberFrame

end SymPlGH.Evaluation.Odd.Record
