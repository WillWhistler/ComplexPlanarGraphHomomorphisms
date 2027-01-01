module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutKeySumsGrading
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutKeySumsM

/-!
# The parity sums of the keyed blocks at the cut

See Lemmas 17.27 and 17.16.

For all the data of a graded coherent matrix-unit gauge at the cut and the parities of the index slots, the keyed
blocks have constant parity sums (`cutKeySumsExists`): the facts of the record at the cut give those of the gauge as
for the typed record evaluation; the parity of the coordinates (`cutGammaK`) is the grading of the fibre in the gauge,
so the coupon families commute with it (`cutFam_comm_grading`) and so do the families of the readers of a typed `X`,
components of even maps along even opened points (`codeCompOf_even`); its difference from the slot parity is fixed
on the ports (`cutCorr_even_congr`, `cutCorr_other_congr`); the root and the counit emit or see the two units of `A`
alike (`CutRecordInputs.hmRoot`, `CutRecordInputs.hmCounit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

section KeySums

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk

/-- **The parity sums of the keyed blocks at the cut** (Lemma 17.27): for all the data of a graded coherent
matrix-unit gauge at the cut and all parities of the index slots with the values `cutSlotPar` on the encodings and zero
at the index zero, the keyed blocks have constant parity sums at every slot letter (`CutKeySums`). -/
theorem cutKeySumsExists : CutKeySumsExists := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R V famA rowA colA blkX rowX colX Kx multX m₀ liveX πX
    hGM τA multPar hGP parI hp0 hpS
  have hσ : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective
  unfold CutKeySums
  intro dflt fam mult rowI colI blkXM multXM ιAM H hinjA hinjX enc encA encE encX crd
  have : Nonempty (I.Gl × Fin (cutSlotN T I R Kx)) := ⟨(1, 0)⟩
  have : NeZero (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) := ⟨Fintype.card_ne_zero⟩
  -- the families of the readers of a typed `X` commute with the parity of the coordinates
  have hrdXΓ : ∀ (o : Bool) (v : Fin I.D) (b c : I.J₀),
      colBlocks (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (someL (physLetterT T R))
          (fun x => gradingOp (cutGammaK I R V hGM.unitary famA rowA colA rowX colX blkX multX m₀ τA multPar x))
          ((physRoles T R).letter (.odd o)) b c *
        codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C)
          ⟨I.RQ ((physRoles T R).letter (.odd o)), (RQ_rRealB I.toCutPalData _).mem⟩ b c (I.e v) =
      codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C)
          ⟨I.RQ ((physRoles T R).letter (.odd o)), (RQ_rRealB I.toCutPalData _).mem⟩ b c (I.e v) *
        colBlocks (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (someL (physLetterT T R))
          (fun x => gradingOp (cutGammaK I R V hGM.unitary famA rowA colA rowX colX blkX multX m₀ τA multPar x))
          ((physRoles T R).letter (.odd o)) b c := by
    intro o v b c
    rw [← cutGammaK_colBlocks I R m₀ hGM τA multPar hGP, codeCompOf_gauge]
    have hev := codeCompOf_even I.C I.par ⟨I.RQ ((physRoles T R).letter (.odd o)), (RQ_rRealB I.toCutPalData _).mem⟩
      b c (I.e v) (I.hparMap _ b c) (fun y t hy => by
        have := I.hparJ codeLetter _ b c b (I.C.pv b (I.e v)) y 1 t (by rw [one_smul]; exact I.hpvEven b (I.e v)) hy
        rwa [one_mul] at this)
    exact (conj_comm_of_comm (V (someL (physLetterT T R) ((physRoles T R).letter (.odd o))) b c) _ _
      (hGM.unitary _ b c).1 hev).symm
  exact cutKeySumFacts_cutM (T := T) (R := R) (F := cutPalB I.toCutPalData) (Pp := I.Pp)
    (gg := FibreGauge.ofLetters I.Rg V hGM.unitary) (C₀ := I.C) (O := cutOpsB I.toCutPalData)
    (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData) (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData)
    (gR := gRZ T R I.Z) (hgR := gRZ_rRealB I.toCutPalData T R) (hzero := rReal_zero_cutPalB I.toCutPalData)
    (e := I.e) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (Tf := I.Tf) (grOf := I.grOf)
    (tagged := (· = cutL .even)) (fam := fam) (mult := mult) (tagIx := I.tagIx) (enc := enc) (H := H) (crd := crd)
    (rowI := rowI) (colI := colI) (blkX := blkXM) (multX := multXM) (liveI := cutLiveK I R liveX) (encA := encA)
    (encE := encE) (encX := encX) (ιA := ιAM) (ML := I.mL) (MR := I.mR)
    (hexM := cutM_hexM (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
      (hGM := hGM))
    (hinjA := hinjA) (hinjX := hinjX)
    (hL := cutM_hL (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
      (hGM := hGM))
    (hR := cutM_hR (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
      (hGM := hGM))
    (hO := I.hO) (hRQA := cutRecord_hRQA T I R) (h_rq_al := cutRecord_hRQAl T I R)
    (h_rq_xl := fun o v b c hc => I.toCutRecordCore.h_rq_xl o v b c hc)
    (hQL := fun o v i r s b c => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).1.symm)
    (hQR := fun o v i r s b c => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).2.symm)
    (hQLl := fun o v i r s b c => (I.toCutRecordCore.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).1.symm)
    (hQRl := fun o v i r s b c => (I.toCutRecordCore.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).2.symm)
    (blkXv := I.blkXv) (h_rq_xblkl := I.toCutRecordCore.h_rq_xblkl) (hmulL := fun o => (I.hmActX o).mulL)
    (hmulR := fun o => (I.hmActX o).mulR) (hcommLR := fun o => (I.hmActX o).commLR)
    (hAbsQ := cutRecord_hAbsQ T I R) (hliveA := cutM_liveA (physRoles T R) (physLetterT T R) liveX)
    (PXf := fun o b c => I.readProjL R (.odd o) b c)
    (hPXlive := fun o b c => cutM_projX (Tf := I.Tf) (hσ := hσ) (hGM := hGM) (b := o) (l := b) (m := c))
    (hQPXl := fun o v b c => ⟨(I.h_rq_pl _ v b c).2, (I.h_rq_pl _ v b c).1⟩)
    (Im := I.impl) (upar := I.upar) (parP := fun y => I.par (.letter y)) (lamL := cutLineParity I.toCutRecordCore)
    (hU := cutCouponUnitLaws T I R) (wIm := I.implDeg) (hIm := I.himplDeg)
    (Γc := cutGammaK I R V hGM.unitary famA rowA colA rowX colX blkX multX m₀ τA multPar)
    (hgΓ := cutGammaK_colBlocks I R m₀ hGM τA multPar hGP) (hΓt := cutGammaK_comm_gaugePt I R m₀ hGM τA multPar hGP)
    (parI := parI) (hpE := fun l j r => hpS (.inr (.inr (.inl (l, j, r)))))
    (blkA := fun g => (I.blkOf g).1)
      (hblkA := cutBlkK_coreA I R (FibreGauge.ofLetters I.Rg V hGM.unitary) famA blkX multX m₀)
    (hpA := fun l g r => cutSlot_parA I R multPar parI hpS (l, g, r)) (hp0 := hp0)
    (hΓX := cutParT_X I R m₀ hGM τA multPar hμ parI hpS) (hBlk := fun bw => physLegLaw_blockB I.toCutPalData T R bw)
    (hmRoot := fun h i p q a c => I.hmRoot R h i p q a c) (hmCounit := fun h i p q a c => I.hmCounit R h i p q a c)
    (hΨ := cutFam_comm_grading I R m₀ hGM τA multPar hGP)
    (hΓA := cutCorr_even_congr I R m₀ hGM τA multPar hμ parI hpS)
    (hΓo := cutCorr_other_congr I R m₀ hGM τA multPar hμ parI hp0) (hrdXΓ := hrdXΓ)

end KeySums

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
