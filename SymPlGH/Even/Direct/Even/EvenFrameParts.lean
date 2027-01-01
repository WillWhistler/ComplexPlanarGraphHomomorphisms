module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberAssembly
public import SymPlGH.Even.Direct.Even.EvenDatumTies

/-!
# The physical frame of the even record datum of the route

Lemmas 14.24, 14.35 and 14.32 (the native record family and its finite type), Lemma 14.35
(Section 14), Lemmas 12.1, 13.19, 13.25, 13.27 and 13.28 and Theorem 13.16.

At a placement of the member frame of the even datum on a residue palette (`SlotPlacementData`: the codes and the
letters on their words with isometric typed charts), the physical frame of the even datum has its closure, its top
wiring and finitely many rays of diagrams at every boundary (`EvenDatumCore.frameParts`), from:

* the memberships of the codes (identity, unit, COPY product and coproduct, crossings, counit) and the adjoint
  closure of the palette;
* the passages of the codes through the carriers of the letters and the coactions of the natural actions of the
  letters, as members;
* the coupons of the datum, zero or members;
* a frame state compressing to the root of the datum, as a member;
* the finite type of the palette.

The ties of the datum (`EvenDatumCore.slotTies`, `EvenDatumCore.slotActionTie`) and the slots carrying the leg values
(`slotPlace`) supply the remaining inputs of `frameParts_of_placement`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame

section Generic

variable {L : ExactFieldPresentation} (D : RecordDatum L) (F : CodeFamily D.sorts) {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))

/-- **The root state is a member** at the placement: the frame state `w₀` on the reference with the empty block. -/
def RootStateMem (w₀ : F.Tup sort → ℂ) : Prop :=
  bankMem D F sort (S.placement sort) .empty (refEmpty D) (slotStateCol D (Sigma.fst : F.Pt → D.sorts) w₀)

variable (R : F.SlotResolution sort D.rdim) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  (slotOf : Fin D.slotWidth → Fin (n + 2)) (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s)
  (hslot : Function.Injective slotOf)

local notation "MFg" => resMemberFrame D F R full slotOf typed hslot (zeroMem D F sort S)

/-- **The coupons are zero or members** at the placement: the compression of every coupon of the datum by the
openings of its words. -/
def CouponsZeroMem : Prop :=
  ∀ k : Fin D.signature.coupons,
    zeroMem D F sort S ((MFg).toPhysical.physWord (.word (D.signature.input k)) ())
      ((MFg).toPhysical.physWord (.word (D.signature.output k)) ())
      (((MFg).toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
        (MFg).toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
          (P := 0) (σ := Attach.sorts (MFg).toPhysical (s := .word (D.signature.input k)) ())
          (σ' := Attach.sorts (MFg).toPhysical (s := .word (D.signature.output k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.signatureMat k).map L.complexEmbedding) *
        (MFg).toPhysical.opening (.word (D.signature.input k)) ())

end Generic

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- The slots of the frame carrying the code lines of the labelled resolution have the sorts of the lines. -/
theorem datumSlot_lineSort (j : Fin (C.datum f conj).slotWord.length) :
    C.sort (lineSlot (C.datum f conj) (C.datumSlot f conj) j) = resSorts (C.datum f conj) j := by
  change _ = (C.datum f conj).slotWord.get j
  rw [RecordDatum.get_slotWord]
  exact slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj) _ _
    (RecordDatum.mem_slotLegs_slotAt _ _)

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (S : SlotPlacementData (C.datum f conj) C.family (Rp := Rp))

end EvenDatumCore

end SymPlGH.Record.Direct
