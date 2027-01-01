module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireRootCut
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Central cuts by actual elements at the member frame placement of the bend datum (Section 13 and Lemma 15.17)

Lemma 15.17 (an available projection is an actual bimodule projection), Section 13.

The left multiplication of the datum by any element, read in `ℂ`, is the compressed left multiplication by its image
(`MergedTies.leftMul_map`; the root is the case `MergedTies.leftMul_root_map`). So the left multiplication by an element
whose image is actual for the ranges of the frame (a compression of a frame state that is a member up to a nonzero
factor) is realized at the member frame placement of the bend datum, and so is the cut of the empty word by it
(`bendWire_realized_leftMul_of_act`, `bendWire_realized_ocut_of_act`), as for the root
(`bendWire_realized_leftMulRoot`). This applies to every available projection, in particular to the transported
roots of the members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace MergedTies

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  {MF : SymPlGH.Evaluation.Frames.MergedFrame D.sorts slots D.rdim} {slotOf : Fin D.slotWidth → MF.Q}
  {ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ} {rC : Fin D.rdim → ℂ}
  (ties : MergedTies D MF slotOf ρ rC)

include ties in
/-- **The left multiplication by an element of the datum read in `ℂ`** is the compressed left multiplication by its
image. -/
theorem leftMul_map (z : D.Reg → L.K) :
    (D.leftMul z).map L.complexEmbedding =
      lineCompLeftMul (MF.ιᴴ * MF.frameMul * (MF.ι ⊗ₖ MF.ι)) (fun a => L.complexEmbedding (z a)) := by
  rw [← MF.mul_eq]
  ext i b
  simp only [Matrix.map_apply, RecordDatum.leftMul, lineCompLeftMul, Matrix.of_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [ties.mul i a b]

end MergedTies

end SymPlGH.Evaluation.Odd.Record

set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

section FrobWirePlacement

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

namespace Placement

variable {N} (Np : N.Placement) {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h)
  (s : Bool)

open scoped RNatCell.Notation.Eb Notation.Rwb Notation.lawsb Notation.WFPB_2

include rd in
/-- **The left multiplication by an actual element is realized** at the member frame placement of the bend datum
(Section 13 and Lemma 15.17): an element whose image is the compression of a frame state that is a member up to a
nonzero factor acts by the frame product with the state on the left. -/
theorem bendWire_realized_leftMul_of_act (z : (Rwb).Reg → X.L.K)
    (hz : (Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R' (fun a => X.L.complexEmbedding (z a))) :
    (WFPB).Realized R'.ι .ref .ref (((Rwb).leftMul z).map X.L.complexEmbedding) := by
  obtain ⟨w₀, ⟨c, hc, hb⟩, hh₀⟩ := hz
  have ties := X.wireCouponsMergedTies R' (Eb) s (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon
    rd (N.wireReadAt R')
  exact (LinePlacement.mergedRealized_leftMul (D := Rwb) (MF := R'.toMergedFrameFull)
    (Rp := FramedCyclicPresentation.localPalette D period) (WFPB)
    ((Np.familyRanges xfer roots C conj keep).fullMul_mem (local_emptyWire xfer S.charts roots C conj keep) Cd)
    w₀ hc hb).congr (WFPB) R'.ι ((ties.leftMul_map z).trans (congrArg (lineCompLeftMul _) hh₀)).symm

include rd in
/-- **The cut of the empty word by an actual element is realized** at the member frame placement of the bend datum. -/
theorem bendWire_realized_ocut_of_act (z : (Rwb).Reg → X.L.K)
    (hz : (Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R' (fun a => X.L.complexEmbedding (z a))) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocut (Rwb) z (RecordDatum.oid (lawsb) [])) :=
  LinePlacement.ORealized.ocut_oid (WFPB) R'.ι (lawsb)
    (Np.bendWire_realized_leftMul_of_act R' xfer roots C conj keep X E rd s z hz)

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
