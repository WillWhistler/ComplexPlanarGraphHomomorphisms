module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireGramAct
public import SymPlGH.Evaluation.Odd.Record.VacuaCentralCut
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellDensity
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The available projections of the datum with the wire are scalars of the whole lifts of the host

Lemmas 15.16 and 15.17 (an available projection is an actual bimodule projection; the projection rule
at the empty word), Lemmas 15.16 and 15.17.

At the datum with the wire, the cut of the empty word by an available projection is realized at the member frame
placement, and so is its carriage to the words of wire letters (`LinePlacement.realized_flatConj`). With the projection
rule on the words of wire letters for the realized maps, the projection acts equally on both sides of every vacuum of
the host of the cell (`RecordVacua.ocut_e_eq_rcut_of_projRule`), so it is a scalar of the whole lifts of the host
(`WireCell.lifts_scalar_of_available`; `Placement.bendAdjoin_lifts_scalar_of_avail`): the input `W.Scalar k` of
`LocalCharts.exists_rcut_reader_eq_ocut`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd
open PlanarCounting.Statement (ExactFieldPresentation)

section FrobWirePlacement

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

namespace Placement

variable (Np : N.Placement) {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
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

open scoped Notation.Ib_Wb_etc_bent Notation.Rwb_lawsb Notation.ActB Notation.WFPB_3

variable (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hP : (WFPB).RootPieces R'.ι (lawsb))

include rd hP in
/-- **An available projection is a scalar of the whole lifts of the host of the cell** (Section 15):
given the projection rule on the words of wire letters for the realized maps and realized readings of the letters on
their words of wire letters. -/
theorem bendAdjoin_lifts_scalar_of_avail {Cw : RecordDatum.WireCell (lawsb)} (hC : Cw.Laws)
    (F : Cw.vacua.FusedLetters)
    (hw : Cw.vacua.ProjRuleOn F.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hφ : ∀ c, (WFPB).ORealized R'.ι (lawsb) (F.φ c)) {k : (Rwb).Reg → X.L.K}
    (hk : bendAvail R' Np xfer roots C conj keep X E k) : (RecordDatum.WireCell.lifts Cw).Scalar k := by
  obtain ⟨hkc, hkk⟩ := bendAvail_centralIdem hk
  have hA : RecordDatum.RecordVacua.AvailableCuts Cw.vacua (· = k) := by
    rintro v h rfl
    by_cases hk0 : (fun a => X.L.complexEmbedding (h a)) = 0
    · have hz : h = 0 := funext fun i => X.L.complexEmbedding.injective ((congrFun hk0 i).trans (map_zero _).symm)
      subst hz
      have e1 : RecordDatum.ocut (Rwb) (0 : (Rwb).Reg → X.L.K) (Cw.vacua.e v) = 0 := ocut_zero_left _
      have e2 : RecordDatum.rcut (lawsb) (0 : (Rwb).Reg → X.L.K) (Cw.vacua.e v) = 0 := rcut_zero_left _
      exact e1.trans e2.symm
    have hact : ActB (fun a => X.L.complexEmbedding (h a)) := hk.2.2.resolve_left hk0
    have hreal := LinePlacement.realized_flatConj hP R'.iso (fun h => local_adjoint C conj keep h) F hφ
      (bendAdjoin_realized_ocut_oid R' Np xfer roots C conj keep X E rd hact)
    exact RecordDatum.RecordVacua.ocut_e_eq_rcut_of_projRule F hw hkc hkk hreal v
  exact RecordDatum.WireCell.lifts_scalar_of_available hC hA rfl hkc

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
