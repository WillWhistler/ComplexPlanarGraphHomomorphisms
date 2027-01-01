module

public import SymPlGH.Evaluation.Odd.Record.FrobFrameCups
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAssembly
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The members of the closure at the member frame of a Frobenius code family placed by ranges

Lemma 15.19 and Section 13.

At the member frame of a family placed by ranges (`CodeRanges.framePlacement`) and the merged frame of a resolution
with its slot images in the full frame (`FrameResolution.toMergedFrameFull`), the members of the closure are zero or
members of the bank (`CodeRanges.frobStateMembers`), given the passages of the lines and of the frame through the words
of letters, the coactions of the readers and the coupons. The unit, the slotwise product and its adjoint of the full
frame, the passage of the lines through the frame and the cups of the lines merged into the frame from either side are
members by `CodeRanges.fullUnit_mem`, `CodeRanges.fullMul_mem`, `CodeRanges.fullMul_adjoint_mem`,
`CodeRanges.linePass_frob_mem`, `CodeRanges.cupLeft_frob_mem` and `CodeRanges.cupRight_frob_mem`; the cups vanish
between sorts and the right merges off the sorts of the lines; the places of the lines have the sorts of the slot word
(`frobLineSlot_sort`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Frames
  PhysicalFrame
open SymPlGH.Record.Direct (emptyChart)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

/-- **The place of the line of a global slot has the sort of the slot word.** -/
theorem frobLineSlot_sort {L : ExactFieldPresentation} (E : RecordDatum L) {F : Codes.FrobCodeFamily E.sorts}
    {C : F.Coords} (R : C.FrameResolution E.rdim) (slotOf : Fin E.slotWidth → C.PlaceQ)
    (typed : ∀ s v, v ∈ slotLegs E s → R.toMergedFrameFull.sortQ (slotOf v) = s) (j : Fin E.slotWord.length) :
    (lineSlot E slotOf j).1 = resSorts E j :=
  (typed _ _ (RecordDatum.mem_slotLegs_slotAt E _)).trans (RecordDatum.get_slotWord E j).symm

namespace CodeRanges

variable {L : ExactFieldPresentation} (E : RecordDatum L) (laws : E.Laws) {F : Codes.FrobCodeFamily E.sorts}
  {V W : ℕ → F.Carrier (Fin q)} (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (C : F.Coords)
  (letterWord : Fin E.letters → Word (Letter (Lp)))
  (letterChart : ∀ a, Matrix (Fin (len (letterWord a)) → Fin q ⊕ Fin q) (Fin (E.letterDim a)) ℂ)
  (letterIso : ∀ a, (letterChart a)ᴴ * letterChart a = 1)
  (letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (letterWord a) j) → ∀ x, letterChart a z x = 0)
  (letterWire : ∀ a, (1 : Matrix (Fin (E.letterDim a)) (Fin (E.letterDim a)) ℂ) ∈ (Lp).currentCodeMapBank
    (shores (letterWord a)) (shores (letterWord a)) (currents (letterWord a)) (currents (letterWord a))
    (letterChart a) (letterChart a))
  (R : C.FrameResolution E.rdim) (slotOf : Fin E.slotWidth → C.PlaceQ)
  (typed : ∀ s v, v ∈ slotLegs E s → R.toMergedFrameFull.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (ρ : ∀ a : Fin E.letters, F.LineP → Matrix (Fin (E.letterDim a)) (Fin (E.letterDim a)) ℂ)
  (Wp : ∀ w : List (Fin E.letters), R.toMergedFrameFull.Passage (WordIdx E.letterDim w))

open scoped Notation.FP Notation.MMFz

include laws full in
/-- **The members of the closure at the member frame of a family placed by ranges** (`MergedStateMembers` with the
members zero or bank members, Lemma 15.19 and Section 13): from the passages of the lines and of the frame through the
words of letters, the coactions of the readers and the coupons, the remaining members being those of the full frame,
of the passage of the lines through the frame and of the cups. -/
theorem frobStateMembers (adj : (Lp).AdjointClosed)
    (passL : ∀ w s, (FP).objPassAt (Wp w).linePass s ∈ (Lp).currentCodeMapBank
      (Fin.append (shores ((FP).lineWord s))
        (shores ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (shores ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (shores ((FP).lineWord s)))
      (Fin.append (currents ((FP).lineWord s))
        (currents ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (currents ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (currents ((FP).lineWord s)))
      (orderedProductChart ((FP).lineChart s)
        ((FP).lettersWordChart R.toMergedFrameFull slotOf typed hslot (FP).ZeroMem w))
      (orderedProductChart ((FP).lettersWordChart R.toMergedFrameFull slotOf typed hslot (FP).ZeroMem w)
        ((FP).lineChart s)))
    (passF : ∀ w, (Wp w).framePass ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (FP).frameWord)
        (shores ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (shores ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (shores (FP).frameWord))
      (Fin.append (currents (FP).frameWord)
        (currents ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (currents ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (currents (FP).frameWord))
      (orderedProductChart (FP).frameChart
        ((FP).lettersWordChart R.toMergedFrameFull slotOf typed hslot (FP).ZeroMem w))
      (orderedProductChart ((FP).lettersWordChart R.toMergedFrameFull slotOf typed hslot (FP).ZeroMem w)
        (FP).frameChart))
    (hδ : ∀ (a : Fin E.letters) (t : Fin (E.readerSys a).w.length),
      (fun (cy : (FP).LineX ((E.readerSys a).w.get t) × Fin (E.letterDim a)) y =>
        ρ a ((FP).linePt cy.1) cy.2 y) ∈
      (Lp).currentCodeMapBank (shores ((FP).letterWord a))
        (Fin.append (shores ((FP).lineWord ((E.readerSys a).w.get t))) (shores ((FP).letterWord a)))
        (currents ((FP).letterWord a))
        (Fin.append (currents ((FP).lineWord ((E.readerSys a).w.get t))) (currents ((FP).letterWord a)))
        ((FP).letterChart a) (orderedProductChart ((FP).lineChart ((E.readerSys a).w.get t)) ((FP).letterChart a)))
    (hcoupon : ∀ k : Fin E.signature.coupons,
      (FP).ZeroMem ((MMFz).toPhysical.physWord (.word (E.signature.input k)) ())
        ((MMFz).toPhysical.physWord (.word (E.signature.output k)) ())
        (((MMFz).toPhysical.opening (.word (E.signature.output k)) ())ᴴ *
          (MMFz).toPhysical.withSpectators (s := .word (E.signature.input k)) (t := .word (E.signature.output k))
            (P := 0) (σ := Attach.sorts (MMFz).toPhysical (s := .word (E.signature.input k)) ())
            (σ' := Attach.sorts (MMFz).toPhysical (s := .word (E.signature.output k)) ())
            (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
            (fun _ => (E.signatureMat k).map L.complexEmbedding) *
          (MMFz).toPhysical.opening (.word (E.signature.input k)) ())) :
    MergedStateMembers E R.toMergedFrameFull slotOf ρ typed hslot (FP).ZeroMem Wp :=
  mergedStateMembers_of_placement E laws R.toMergedFrameFull (FP) slotOf typed hslot ρ Wp adj
    (Cr.fullUnit_mem ew C) (Cr.fullMul_mem ew C) (Cr.fullMul_adjoint_mem ew adj C)
    (fun _ a c => R.toMergedFrameFull.linePass ((FP).linePt a.2) a.1 ((FP).linePt c.1) c.2) (fun _ _ _ => rfl)
    (fun s => Cr.linePass_frob_mem E full ew C letterWord letterChart letterIso letterTyped letterWire R s)
    passL passF hδ (fun c c' h => cup_frob_eq_zero E C R c c' h)
    (fun j => Cr.cupLeft_frob_mem E full ew C letterWord letterChart letterIso letterTyped letterWire R adj
      (lineSlot E slotOf j) (resSorts E j) (frobLineSlot_sort E R slotOf typed j))
    (fun j c h => frameRight_frob_eq_zero E C R c (lineSlot E slotOf j)
      fun h' => h (h'.trans (frobLineSlot_sort E R slotOf typed j)))
    (fun j => Cr.cupRight_frob_mem E full ew C letterWord letterChart letterIso letterTyped letterWire R adj
      (lineSlot E slotOf j) (resSorts E j) (frobLineSlot_sort E R slotOf typed j))
    hcoupon

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
