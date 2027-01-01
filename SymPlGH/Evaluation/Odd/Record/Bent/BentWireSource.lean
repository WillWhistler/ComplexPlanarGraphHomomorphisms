module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireFused
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The identification of the fused letter of the right shore with the wire word, realized at the bend frame

Lemma 15.17 (the fused letters read on the wire words by unitaries), Section 13, Lemma 15.17 and Theorem 15.22.

At the member frame placement of the bend datum of the left shore, the identification of the fused letter of the right
shore with the wire word `[wireDual, wire]` through the normalised source (`fusedSourceIso`) is realized
(`bendWire_realized_fusedSourceIso`): it is the completion of `U̅ ⊗ U`, read on the flat words by the tensor product
of the conjugate edge map and the edge map of the right shore. So the readings of all the letters of the wire datum on
words of wire letters are realized there (`bendWire_realized_wireφ`).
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
  (hX : X.SupportRecord pair)
  (hwire : ∀ d : Degree period, d = ExpansionTable.pairDegV period false ∨ d = -ExpansionTable.pairDegV period false →
    (Np.familyRanges xfer roots C conj keep).LetterCoactionActual
      (N.letterSort (Charged.chargeOf period (Charged.dletter period false d))) (Charged.dletter period false d)
      (S.rd (Charged.chargeOf period (Charged.dletter period false d))).proj)
  {UL : Matrix (Fin q) (Fin q) X.L.K}
  (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j)

open scoped RNatCell.Notation.Eb RNatCell.Notation.WFPB_2

set_option maxHeartbeats 1200000

include hX hwire hUL rd hδ in
/-- **The identification of the fused letter of the right shore with the wire word through the normalised source is
realized** at the member frame placement of the bend datum (Lemma 15.17): the completion of `U̅ ⊗ U`. -/
theorem bendWire_realized_fusedSourceIso :
    (WFPB).ORealized R'.ι (X.bendWireDatum_laws (Eb) false)
      (X.fusedSourceIso R' (Eb) (X.adjoinWireDatum_laws (Eb) false) UL) :=
  (Np.familyRanges xfer roots C conj keep).wireCoupons_realized_ocomplete
    (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (Eb) false
    C (Exists.elim Y.sLive fun i _ => Fin.pos i) (ResolvedChargedData.bendWireDatum X (Eb) false).coupons
    (ResolvedChargedData.bendWireDatum X (Eb) false).couponIn (ResolvedChargedData.bendWireDatum X (Eb) false).couponOut
    (ResolvedChargedData.bendWireDatum X (Eb) false).coupon
    (Np.bendWire_rootPieces R' xfer roots C conj keep X E rd hδ hX false hwire) _
    (CodeRanges.adjoinWire_flatRead_fusedSource Cd R' X (Eb) (Exists.elim Y.sLive fun i _ => Fin.pos i)
      (X.adjoinWireDatum_laws (Eb) false) hUL)

set_option maxHeartbeats 200000

set_option maxHeartbeats 1200000

include hX hwire hUL rd hδ in
/-- **The readings of the letters of the wire datum on words of wire letters are realized** at the member frame
placement of the bend datum (Lemma 15.17): the identity on a wire letter, the matching of coordinates on the fused
letter of the left shore, the identification through the normalised source on the fused letter of the right shore. -/
theorem bendWire_realized_wireφ (c : Fin (X.adjoinWireDatum (Eb) false).letters) :
    (WFPB).ORealized R'.ι (X.bendWireDatum_laws (Eb) false)
      (X.wireφ R' (Eb) (X.adjoinWireDatum_laws (Eb) false) UL c) := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · exact LinePlacement.ORealized.oid _
  · exact LinePlacement.ORealized.oid _
  · exact Np.bendWire_realized_fusedWireIso R' xfer roots C conj keep X E rd hδ hX hwire
  · exact Np.bendWire_realized_fusedSourceIso R' xfer roots C conj keep X E rd hδ hX hwire hUL

set_option maxHeartbeats 200000

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
