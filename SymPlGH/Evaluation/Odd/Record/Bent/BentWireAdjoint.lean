module

public import SymPlGH.Evaluation.Odd.Record.PhysMemberAdjoint
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWirePlacement
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Adjoints of maps whose value at the unit is realized at the bend frame

Section 13 (the regular projection is central for the full product of the frame; reflection takes the adjoint),
Lemmas 13.19 and 15.17.

At the member frame placement of the bend datum of a shore, the full product of the frame and its full unit are
members, and the regular projection is central for the full product; so the adjoint of the full product carries the
full unit to the coproduct of the unit read on the first leg (`kron_conjTranspose_fullMul`), and the value at the unit
of the adjoint of a map commuting with the left multiplications is realized when that of the map is
(`FrobNewCodes.Placement.uRealized_oadj_bendWire`).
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
open scoped Kronecker

section FrobWirePlacement

open SymPlGH.Even.Record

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
  (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h)
  (hX : X.SupportRecord pair) (s : Bool)
  (hwire : ∀ d : Degree period, d = ExpansionTable.pairDegV period s ∨ d = -ExpansionTable.pairDegV period s →
    (Np.familyRanges xfer roots C conj keep).LetterCoactionActual
      (N.letterSort (Charged.chargeOf period (Charged.dletter period s d))) (Charged.dletter period s d)
      (S.rd (Charged.chargeOf period (Charged.dletter period s d))).proj)

open scoped RNatCell.Notation.Eb Notation.Rwb Notation.lawsb Notation.PFB Notation.WFPB_2

/-- **The value at the unit of the adjoint of a map of the bend datum commuting with the left multiplications is
realized when that of the map is** (Section 13 and Lemma 15.17): through the adjoint of the full product of the frame
on the full unit. -/
theorem uRealized_oadj_bendWire {u v : List (Fin (Rwb).letters)} {f : (Rwb).OMap u v}
    (hc : (Rwb).LeftComm (lawsb) f) (h : (WFPB).URealized R'.ι (lawsb) f) :
    (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) f) := by
  have hμ : (Rwb).mulMat.map X.L.complexEmbedding = R'.ιᴴ * Cd.fullMul * (R'.ι ⊗ₖ R'.ι) := by
    rw [← R'.compMul_eq_fullMul]
    ext i ⟨a, b⟩
    exact X.emb_mul_eq i a b
  have hK := kron_conjTranspose_fullMul R'.ι R'.iso Cd.fullMul Cd.fullUnit
    R'.fullMul_mul_range_kronecker_one R'.fullMul_mul_one_kronecker_range
  rw [← hμ] at hK
  have hF : Cd.fullMul ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (WFPB).frameWord) (shores (WFPB).frameWord)) (shores (WFPB).frameWord)
      (Fin.append (currents (WFPB).frameWord) (currents (WFPB).frameWord)) (currents (WFPB).frameWord)
      (orderedProductChart (WFPB).frameChart (WFPB).frameChart) (WFPB).frameChart :=
    (Np.familyRanges xfer roots C conj keep).fullMul_mem (local_emptyWire xfer S.charts roots C conj keep) Cd
  have hW : (WFPB).ShapeMem .ref (.prod .ref .ref) Cd.fullMulᴴ :=
    (WFPB).shapeMem_adjoint (fun h => local_adjoint C conj keep h)
      (Or.inr (ResiduePalette.scaledMem_of_mem ((WFPB).frameMul_bank hF)))
  have hu : (Matrix.of fun t (_ : Unit) => Cd.fullUnit t () : Matrix Cd.frameCode.H Unit ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).ScaledMem (shores (.empty : Word (Letter _)))
        (shores (WFPB).frameWord) (currents (.empty : Word (Letter _))) (currents (WFPB).frameWord)
        (SymPlGH.Record.Direct.emptyChart q) (WFPB).frameChart :=
    ResiduePalette.scaledMem_of_mem ((Np.familyRanges xfer roots C conj keep).fullUnit_mem
      (local_emptyWire xfer S.charts roots C conj keep) Cd)
  exact LinePlacement.uRealized_oadj_of_comul (fun h => local_adjoint C conj keep h) hu
    (CodeRanges.adjoinWire_unitTie Cd R' X (Eb) s) hW hK hc h

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
