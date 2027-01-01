module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWirePlacement
public import SymPlGH.Evaluation.Odd.Record.RealizedCentralCut
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The root at the member frame placement of the bend datum

Section 13 and Lemma 15.17.

At the member frame placement of the bend datum of the fused datum with the wire of a shore, the root of the datum is
the compression of a frame state that is a member up to a nonzero factor, the root being a minimal nonzero available
projection. So the left multiplication by the root is realized (`bendWire_realized_leftMulRoot`: the frame product with
the state on the left, `LinePlacement.mergedRealized_leftMul`, read through the ties of the datum with the merged frame
of the resolution), and the cut of the empty word by the root is realized (`bendWire_realized_ocutRoot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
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

include hav rd in
/-- **The left multiplication by the root is realized** at the member frame placement of the bend datum (Section 13 and
Lemma 15.17): the root is the compression `ιᴴ w₀` of a frame state `w₀` that is a member up to a nonzero factor, and
the left multiplication by `ιᴴ w₀` is realized by the frame product with the state on the left. -/
theorem bendWire_realized_leftMulRoot :
    (WFPB).Realized R'.ι .ref .ref (((Rwb).leftMul (Rwb).root).map X.L.complexEmbedding) := by
  obtain ⟨w₀, ⟨c, hc, hb⟩, hh₀⟩ := hav.1.2.2.resolve_left hav.2.1
  have ties := X.wireCouponsMergedTies R' (Eb) s (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon
    rd (N.wireReadAt R')
  exact (LinePlacement.mergedRealized_leftMul (D := Rwb) (MF := R'.toMergedFrameFull)
    (Rp := FramedCyclicPresentation.localPalette D period) (WFPB)
    ((Np.familyRanges xfer roots C conj keep).fullMul_mem (local_emptyWire xfer S.charts roots C conj keep) Cd)
    w₀ hc hb).congr (WFPB) R'.ι (ties.leftMul_root_map.trans (congrArg (lineCompLeftMul _) hh₀)).symm

include hav rd in
/-- **The cut of the empty word by the root is realized** at the member frame placement of the bend datum. -/
theorem bendWire_realized_ocutRoot :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocut (Rwb) (Rwb).root (RecordDatum.oid (lawsb) [])) :=
  LinePlacement.ORealized.ocut_oid (WFPB) R'.ι (lawsb)
    (Np.bendWire_realized_leftMulRoot R' xfer roots C conj keep X E rd hav s)

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
