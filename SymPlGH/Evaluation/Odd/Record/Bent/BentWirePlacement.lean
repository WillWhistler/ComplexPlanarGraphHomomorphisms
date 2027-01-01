module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWirePhys
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Maps realized physically at the physical frame of the bend datum of a shore

Section 13, Lemmas 15.17, 15.18 and 15.19 and Theorem 15.22.

At the member frame placement of the bend datum of the fused datum with the wire of a shore
(`FrobNewCodes.Placement.bendWireFramePlacement`), when the coactions of the support readers at the two wire letters
are actual: the pieces of the record terms are realized (`bendWire_rootPieces`); a realized bimodule map is realized
physically with its adjoint at the physical frame (`ophys_of_oRealized_bendWire`); so are the cups of the letters
(`ophys_ocup_bendWire`) and the readers of the slot pieces and the genuine dual pieces
(`ophys_wireSmReader_bendWire`).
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
  (finite : C.HasFiniteRawType)
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X E rd)
  (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h)
  (hX : X.SupportRecord pair) (s : Bool)
  (hwire : ∀ d : Degree period, d = ExpansionTable.pairDegV period s ∨ d = -ExpansionTable.pairDegV period s →
    (Np.familyRanges xfer roots C conj keep).LetterCoactionActual
      (N.letterSort (Charged.chargeOf period (Charged.dletter period s d))) (Charged.dletter period s d)
      (S.rd (Charged.chargeOf period (Charged.dletter period s d))).proj)

open scoped RNatCell.Notation.Eb Notation.Rwb Notation.lawsb Notation.PFB

/-- **The member frame placement at the bend datum of the fused datum with the wire of a shore** (Lemma 17.24): that
of the datum with the wire with the coupons of the bend datum. -/
abbrev bendWireFramePlacement : LinePlacement (Rwb) (Sigma.fst : N.family.LineP → _) Cd.frameCode.H
    (Rp := FramedCyclicPresentation.localPalette D period) :=
  (Np.familyRanges xfer roots C conj keep).wireCouponsFramePlacement (Np.familyRanges_full xfer roots C conj keep)
    (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (Eb) s C (Exists.elim Y.sLive fun i _ => Fin.pos i)
    (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon

open scoped Notation.WFPB_2

include hX hwire rd hδ in
/-- **The realized pieces of the record terms at the bend datum of the fused datum with the wire of a shore**
(Section 13 and Lemmas 15.17 and 15.18): when the coactions of the support readers at the two wire letters of
the shore are actual. -/
theorem bendWire_rootPieces : (WFPB).RootPieces R'.ι (lawsb) := by
  have hV := Np.chargedReaderActual_of_coaction R' xfer roots C conj keep _ (hwire
      (ExpansionTable.pairDegV period s) (Or.inl rfl))
  have hVd := Np.chargedReaderActual_of_coaction R' xfer roots C conj keep _ (hwire
      (-(ExpansionTable.pairDegV period s)) (Or.inr rfl))
  exact (Np.familyRanges xfer roots C conj keep).wireCoupons_rootPieces
    (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (Eb) s C
    (Exists.elim Y.sLive fun i _ => Fin.pos i) (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon
    (lawsb) (fun h => local_adjoint C conj keep h) rd (N.wireReadAt R')
    hδ hV
    ((congrArg ((Np.familyRanges xfer roots C conj keep).ChargedReaderActual Cd R' (N.readers R') (N.wireReadAt R'))
      (X.dual_wireLetter s)).mpr hVd)
    (X.bendWire_couponsRead (Eb) s pair C (X.couponsFlat_of_supportRecord (Eb) hX C))

include finite hav hX hwire rd hδ in
/-- **A bimodule map realized at the member frame placement of the bend datum is realized physically with its
adjoint at its physical frame** (Lemmas 17.24 and 15.19). -/
theorem ophys_of_oRealized_bendWire {u v : List (Fin (Rwb).letters)} {f : (Rwb).OMap u v}
    (hf : (Rwb).OBimod (lawsb) f) (h : (WFPB).ORealized R'.ι (lawsb) f) : OPhys (lawsb) (PFB) f :=
  (Np.familyRanges xfer roots C conj keep).ophys_of_oRealized_wireCoupons
    (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (Eb) s C
    (Exists.elim Y.sLive fun i _ => Fin.pos i) (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon (lawsb)
    (Np.bendWire_physFrameParts R' xfer roots C conj keep finite X E rd hδ hav hX s hwire).1
    (fun h => local_adjoint C conj keep h) hf h

include hX hwire rd hδ in
/-- **The opened cup of every letter of the bend datum is realized** at its member frame placement
Lemma 13.25 and Theorem 15.22. -/
theorem bendWire_realized_ocup (b : Fin (Rwb).letters) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocup (lawsb) b) :=
  (Np.familyRanges xfer roots C conj keep).wireCoupons_realized_ocup
    (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (Eb) s
    C (Exists.elim Y.sLive fun i _ => Fin.pos i) (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon pair
    (Np.bendWire_rootPieces R' xfer roots C conj keep X E rd hδ hX s hwire) b

include hX hwire rd hδ in
/-- **The opened cap of every letter of the bend datum is realized** at its member frame placement. -/
theorem bendWire_realized_ocap (b : Fin (Rwb).letters) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.ocap (lawsb) b) :=
  (Np.familyRanges xfer roots C conj keep).wireCoupons_realized_ocap
    (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (Eb) s
    C (Exists.elim Y.sLive fun i _ => Fin.pos i) (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon pair
    (Np.bendWire_rootPieces R' xfer roots C conj keep X E rd hδ hX s hwire) b

include finite hav hX hwire rd hδ in
/-- **The opened cup of every letter of the bend datum is realized physically with its adjoint**
(Lemmas 13.25 and 15.17 and Theorem 15.22: the cup in the chart). -/
theorem ophys_ocup_bendWire (b : Fin (Rwb).letters) : OPhys (lawsb) (PFB) (RecordDatum.ocup (lawsb) b) :=
  Np.ophys_of_oRealized_bendWire R' xfer roots C conj keep finite X E rd hδ hav hX s hwire
    (RecordDatum.obimod_ocup _ b) (Np.bendWire_realized_ocup R' xfer roots C conj keep X E rd hδ hX s hwire b)

open scoped RNatCell.Notation.Wb_hWb RNatCell.Notation.Fb

set_option maxHeartbeats 1000000 in
include hX hwire rd hδ in
/-- **The readers of the slot pieces and the genuine dual pieces of the fused datum, read in the bend datum, are
realized** at its member frame placement (Section 15): opened readers or identities, or their mates,
through the realized cups and caps. -/
theorem bendWire_realized_wireSmReader (laws₀ : (Fb).Laws)
    (p : Fin (Fb).slotMatePieces) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.wireSmReader (Wb) laws₀ p) :=
  LinePlacement.realized_wireSmReader (R₀ := Fb) (W := Wb) (Lp := WFPB)
    (lawsW := lawsb) (Np.bendWire_rootPieces R' xfer roots C conj keep X E rd hδ hX s hwire) R'.iso
    (fun h => local_adjoint C conj keep h) (Np.bendWire_realized_ocup R' xfer roots C conj keep X E rd hδ hX s hwire)
    (Np.bendWire_realized_ocap R' xfer roots C conj keep X E rd hδ hX s hwire) laws₀ (hWb) p

include finite hav hX hwire rd hδ in
/-- **The readers of the slot pieces and the genuine dual pieces of the fused datum, read in the bend datum, are
realized physically with their adjoints** (Section 13 and Lemmas 15.17 and 15.18). -/
theorem ophys_wireSmReader_bendWire (laws₀ : (Fb).Laws)
    (p : Fin (Fb).slotMatePieces) :
    OPhys (lawsb) (PFB) (RecordDatum.wireSmReader (Wb) laws₀ p) :=
  Np.ophys_of_oRealized_bendWire R' xfer roots C conj keep finite X E rd hδ hav hX s hwire
    (RecordDatum.obimod_wireSmReader laws₀ (hWb) p)
    (Np.bendWire_realized_wireSmReader R' xfer roots C conj keep X E rd hδ hX s hwire laws₀ p)

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
