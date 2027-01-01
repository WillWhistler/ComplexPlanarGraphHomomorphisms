module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWirePlacement
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCouponsWordMem

/-!
# Members at the word shapes of the member frame of the bend datum

Section 13 and Lemma 15.16.

The member frame placement at the bend datum of the fused datum with the wire of a shore
(`FrobNewCodes.Placement.bendWireFramePlacement`) places the words of letters as the member frame of the datum with the
wire: a nonzero member between two word shapes beside the frame word is a scaled member at the charts of the words at
the datum with the wire (`FrobNewCodes.Placement.bendWireFramePlacement_scaledMem_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

/-- **A nonzero member between the word shapes of the member frame at the bend datum is a scaled member at the charts
of the words at the datum with the wire** (Lemma 17.24): the bend datum differs from the datum with the wire only in the
coupons (`CodeRanges.wireCouponsFramePlacement_scaledMem_word`). -/
theorem bendWireFramePlacement_scaledMem_word (X : ResolvedChargedData D period R'.toSlotFrame
      (R'.carrierLetters N.charged) N.letterSort (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) (s : Bool) (w : List (Fin (X.adjoinWireDatum E s).letters))
    {G : Matrix (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E s).letterDim w)
      (Cd.frameCode.H × WordIdx (X.adjoinWireDatum E s).letterDim w) ℂ}
    (h : (Np.bendWireFramePlacement R' xfer roots C conj keep X E s).ShapeMem (.prod .ref (.word w))
      (.prod .ref (.word w)) G) (hG : G ≠ 0) :
    G ∈ (FramedCyclicPresentation.localPalette D period).ScaledMem
      (shores (.tensor ((Np.familyRanges xfer roots C conj keep).wordAmb Cd.frameWord)
        (((Np.familyRanges xfer roots C conj keep).adjoinWireFramePlacement
          (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X E s C
          (Exists.elim Y.sLive fun i _ => Fin.pos i)).wordW w)))
      (shores (.tensor ((Np.familyRanges xfer roots C conj keep).wordAmb Cd.frameWord)
        (((Np.familyRanges xfer roots C conj keep).adjoinWireFramePlacement
          (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X E s C
          (Exists.elim Y.sLive fun i _ => Fin.pos i)).wordW w)))
      (currents (.tensor ((Np.familyRanges xfer roots C conj keep).wordAmb Cd.frameWord)
        (((Np.familyRanges xfer roots C conj keep).adjoinWireFramePlacement
          (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X E s C
          (Exists.elim Y.sLive fun i _ => Fin.pos i)).wordW w)))
      (currents (.tensor ((Np.familyRanges xfer roots C conj keep).wordAmb Cd.frameWord)
        (((Np.familyRanges xfer roots C conj keep).adjoinWireFramePlacement
          (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X E s C
          (Exists.elim Y.sLive fun i _ => Fin.pos i)).wordW w)))
      (orderedProductChart ((Np.familyRanges xfer roots C conj keep).wordChart Cd.frameWord)
        (((Np.familyRanges xfer roots C conj keep).adjoinWireFramePlacement
          (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X E s C
          (Exists.elim Y.sLive fun i _ => Fin.pos i)).wordCh w))
      (orderedProductChart ((Np.familyRanges xfer roots C conj keep).wordChart Cd.frameWord)
        (((Np.familyRanges xfer roots C conj keep).adjoinWireFramePlacement
          (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X E s C
          (Exists.elim Y.sLive fun i _ => Fin.pos i)).wordCh w)) :=
  CodeRanges.wireCouponsFramePlacement_scaledMem_word _ _ _ _ _ _ _ _ _ _ _ _ _ _ w h hG

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
