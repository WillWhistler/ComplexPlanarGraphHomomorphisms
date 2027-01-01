module

public import SymPlGH.Evaluation.Odd.Record.EntryBentDensities
public import SymPlGH.Evaluation.Odd.Record.Bent.BentNeutralCut
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReaderTerms
public import SymPlGH.Evaluation.Odd.Record.Wire.WireMemberRealized
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftWordPasses
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The bent trees and caps of the cut charts of a corner of the bend datum are neutral

Lemmas 15.16 and 15.17 and Theorem 15.20 (the projection rule for the densities of the tree states and cap systems),
Lemmas 15.17, 15.23 and 17.24.

At a corner `c₀` of the bend datum, with positions and carriers, the charts of the slot pieces are the uncut charts cut
by `c₀`, the whole lifts being actual over the uncut charts with the generators of the uncut charts and the vacua, which
are realized physically at the bend frame (`RNatCell.BentCornerParts.charts_facts`). The readers of the slot pieces and
the readings of the letters are realized at the member frame placement, so the densities of the reader terms and reader
cups at the uncut readers, carried to the words of wire letters, are realized (`readerTerm_good`, `readerCup_good`).
When the projection rule holds on the words of wire letters for the realized maps, every whole type passes these
densities, and so the bent trees and caps at the cut charts are neutral (`RNatCell.BentCornerParts.neutral`, from
`neutralMap_bentTree_cutBy`, `neutralMap_bentCap_cutBy`); at every corner of cell premises with the rule
(`RNatCell.BentCellPremises.neutral`), so the cell premises with the rule have the block densities at every corner
(`rnatBentInputs_of_cells`). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts



section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_qB_etc
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb Notation.wW Notation.dW Notation.HW
  Notation.baseW Notation.rdW Notation.hbW_hιW


variable {cell Np R' X E}

open scoped Notation.tyK_2 Notation.EXK_SCh_etc Notation.Pf Notation.κf


set_option maxHeartbeats 600000 in
include Np in
include rd hδ in
/-- **The bent trees and caps of the cut charts of a corner are neutral**
(Lemmas 13.28, 15.16 and 15.17, Theorem 15.20),
when the projection rule holds on the words of wire letters of the cell for the maps realized at the member frame
placement: the densities of the reader terms and reader cups at the uncut readers, carried to the words of wire
letters, are realized, so every whole type passes them (`passes_of_vcables`, `projRule_of_fused_sq`), and their bends
at the cut charts are neutral (`neutralMap_bentTree_cutBy`, `neutralMap_bentCap_cutBy`). -/
theorem BentCornerParts.neutral (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerParts B c₀ hc tyN)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) : Pt.Neutral := by
  have hF := Pt.charts_facts rd hδ hav hsupp
  have hW := WireCell.lifts_laws B.hC
  have hcs : (Rb).star c₀ = c₀ := hc.2.1
  have hcc : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hcap : OPhys (lawsb) (PFB) (ocap (lawsb) wW) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hcap' : OPhys (lawsb) (PFB) (ocap (lawsb) ((Rb).dual wW)) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hFφ : ∀ c, OPhys (lawsb) (PFB) (B.Fl.φ c) := fun c =>
    Np.ophys_of_oRealized_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire (B.Fl.obimod_φ c) (B.hreal c)
  have hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseW a)) := fun a =>
    Np.ophys_ocup_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hrd : ∀ a, OPhys (lawsb) (PFB) (rdW a) := fun a =>
    Np.ophys_wireSmReader_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire a
  have hparts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
    false hwire
  have hl : ∀ a, OPhys (lawsb) (PFB) ((EXK).lact a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_lact cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hr : ∀ a, OPhys (lawsb) (PFB) ((EXK).ract a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_ract cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hb : ∀ v, B.Cw.vacua.sqrtb v ≠ 0 := fun v => WireCell.root_ne_zero B.hC v
  have hXg : PhysicalGens (PFB) (XGK) :=
    RecordVacua.ExteriorActions.physicalGens_charts hparts.1 B.hPV hb hl hr hcup (fun a => (hrd a).2.1)
  -- the readers of the slot pieces and their laws
  have hroot := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hrdS : ∀ a, (WFPB).ORealized R'.ι (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a => by
    have h := LinePlacement.realized_adjoinWire_slotPieceReader hroot (Ib).laws (hWb) a
    rw [adjoinWire_map_slotPieceReader (Ib).laws (hWb) a] at h
    exact h
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a =>
    RecordDatum.obimod_readerOfSlot (lawsb) _
  have hrdadj : ∀ a, oadj (lawsb) (wireSlotReader (Wb) (lawsb) a) = wireSlotReader (Wb) (lawsb) a := fun a =>
    RecordDatum.oadj_readerOfSlot (lawsb) _
  have hls : ∀ a, (wemb ∘ (Ib).datum.slotPieceBase) a ∈ Set.range wemb ∧
      (Rb).dual ((wemb ∘ (Ib).datum.slotPieceBase) a) ∈ Set.range wemb := fun a => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  -- the projection rule for the realized densities
  have hPR : ∀ {T : List (Fin (Rb).letters)} (v : (Rb).OMap [] T), OPinAdj (CLB) (XGK) v →
      (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocomp (lawsb) v (oadj (lawsb) v))) →
      (Rb).OBimod (lawsb) (ocomp (lawsb) v (oadj (lawsb) v)) → ∀ μ : (Ib).L.K, μ ≠ 0 →
      ocomp (lawsb) (ocomp (lawsb) v (oadj (lawsb) v)) (ocomp (lawsb) v (oadj (lawsb) v)) =
        μ • ocomp (lawsb) v (oadj (lawsb) v) →
      ∀ t, (WireCell.lifts B.Cw).PassesMap t (ocomp (lawsb) v (oadj (lawsb) v)) :=
    fun _ _ hG hbv μ hμ hsq => RecordDatum.RecordVacua.passes_of_vcables B.hY hbv fun w =>
      RecordDatum.RecordVacua.projRule_of_fused_sq B.Fl hw w _ hG hbv μ hμ hsq
  refine And.intro (fun M t _ ℓ => ?_) (fun M cs _ ℓ => ?_)
  · exact neutralMap_bentTree_cutBy (hc := hc.1.1) (hcc := hcc) (hcs := hcs) (hls := hls) (hrdb := hrdb)
      (hrdadj := hrdadj) hc.1.2 hF.2.2.2.1 hW hF.1 hparts.1 hparts.2.1 hparts.2.2 hXg
      (fun {_} v => (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocomp (lawsb) v (oadj (lawsb) v)))) hPR M t ℓ
      (LinePlacement.readerTerm_good hroot R'.iso
      (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal hrdS M t ℓ)
  · exact neutralMap_bentCap_cutBy (hc := hc.1.1) (hcc := hcc) (hcs := hcs) (hls := hls) (hrdb := hrdb)
      (hrdadj := hrdadj) hc.1.2 hF.2.2.2.1 hW hF.1 hparts.1 hparts.2.1 hparts.2.2 hXg
      (fun {_} v => (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocomp (lawsb) v (oadj (lawsb) v)))) hPR M cs ℓ
      (LinePlacement.readerCup_good hroot R'.iso
      (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal hrdS M cs ℓ)

include rd hδ in
/-- **The bent trees and caps of the cut charts are neutral at every corner of cell premises** with the projection
rule on the words of wire letters of the cell for the realized maps (Section 15). -/
theorem BentCellPremises.neutral (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) (c₀ : (Rb).Reg → (Ib).L.K)
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    {tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerParts B c₀ hc tyN) : Pt.Neutral :=
  Pt.neutral rd hδ hav hsupp hw

include rd hδ in
/-- **The block densities at every corner of cell premises with the projection rule** (Theorem 15.20 and Lemma 15.24):
the bent trees and caps of the cut charts being neutral (`BentCornerParts.neutral`), the densities of
`BentCornerParts.densities`. -/
theorem BentCellPremises.cornerDensities_of (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (B : BentCellPremises cell Np R' X E)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) :
    B.CornerDensities hatoms :=
  fun _ _ _ _ Pt => ⟨Pt.densities rd hδ hav hsupp (Pt.neutral rd hδ hav hsupp hw)⟩

open scoped Notation.EXT Notation.XGT

set_option maxHeartbeats 600000 in
include Np in
include rd hδ in
/-- **The bent trees and caps of the cut charts at a class corner are neutral**
(Lemmas 13.28, 15.16 and 15.17, Theorem 15.20): as `BentCornerParts.neutral`, at a class corner
passing the vacua and the readers, a whole-lift scalar
(`neutralMap_bentTree_cutByPass`, `neutralMap_bentCap_cutByPass`). -/
theorem BentCornerPartsMem.neutral (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    {tyM : ∀ e, Mb c₀ e → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerPartsMem B c₀ hc Mb tyM)
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) {e : (Rb).Reg → (Ib).L.K} (he : Mb c₀ e)
    (hT : ∀ a, ocut (Rb) e (rdW a) = rcut (lawsb) e (rdW a))
    (hR : ∀ a, ocut (Rb) e (wireSlotReader (Wb) (lawsb) a) = rcut (lawsb) e (wireSlotReader (Wb) (lawsb) a))
    (hS : (WireCell.lifts B.Cw).Scalar e)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) : Pt.NeutralAt he := by
  have hF := Pt.charts_facts rd hδ hav hsupp hMb hV he hT
  have hW := WireCell.lifts_laws B.hC
  have hcC : (Rb).IsCentral e := hMb.central c₀ e he
  have hcs : (Rb).star e = e := MemberLaws.star R' X E hMb he
  have hcc : (Rb).prod e e = e := hMb.idem c₀ e he
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hcap : OPhys (lawsb) (PFB) (ocap (lawsb) wW) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hcap' : OPhys (lawsb) (PFB) (ocap (lawsb) ((Rb).dual wW)) :=
    Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hFφ : ∀ c, OPhys (lawsb) (PFB) (B.Fl.φ c) := fun c =>
    Np.ophys_of_oRealized_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire (B.Fl.obimod_φ c) (B.hreal c)
  have hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseW a)) := fun a =>
    Np.ophys_ocup_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _
  have hrd : ∀ a, OPhys (lawsb) (PFB) (rdW a) := fun a =>
    Np.ophys_wireSmReader_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire a
  have hparts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
    false hwire
  have hl : ∀ a, OPhys (lawsb) (PFB) ((EXT).lact a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_lact cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hr : ∀ a, OPhys (lawsb) (PFB) ((EXT).ract a) := fun a =>
    FrobNewCodes.Placement.ophys_bentExterior_ract cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
      hcap' hrd hFφ B.hbp_p B.hξ a
  have hb : ∀ v, B.Cw.vacua.sqrtb v ≠ 0 := fun v => WireCell.root_ne_zero B.hC v
  have hXg : PhysicalGens (PFB) (XGT) :=
    RecordVacua.ExteriorActions.physicalGens_charts hparts.1 B.hPV hb hl hr hcup (fun a => (hrd a).2.1)
  have hroot := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hrdS : ∀ a, (WFPB).ORealized R'.ι (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a => by
    have h := LinePlacement.realized_adjoinWire_slotPieceReader hroot (Ib).laws (hWb) a
    rw [adjoinWire_map_slotPieceReader (Ib).laws (hWb) a] at h
    exact h
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a =>
    RecordDatum.obimod_readerOfSlot (lawsb) _
  have hrdadj : ∀ a, oadj (lawsb) (wireSlotReader (Wb) (lawsb) a) = wireSlotReader (Wb) (lawsb) a := fun a =>
    RecordDatum.oadj_readerOfSlot (lawsb) _
  have hPR : ∀ {T : List (Fin (Rb).letters)} (v : (Rb).OMap [] T), OPinAdj (CLB) (XGT) v →
      (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocomp (lawsb) v (oadj (lawsb) v))) →
      (Rb).OBimod (lawsb) (ocomp (lawsb) v (oadj (lawsb) v)) → ∀ μ : (Ib).L.K, μ ≠ 0 →
      ocomp (lawsb) (ocomp (lawsb) v (oadj (lawsb) v)) (ocomp (lawsb) v (oadj (lawsb) v)) =
        μ • ocomp (lawsb) v (oadj (lawsb) v) →
      ∀ t, (WireCell.lifts B.Cw).PassesMap t (ocomp (lawsb) v (oadj (lawsb) v)) :=
    fun _ _ hG hbv μ hμ hsq => RecordDatum.RecordVacua.passes_of_vcables B.hY hbv fun w =>
      RecordDatum.RecordVacua.projRule_of_fused_sq B.Fl hw w _ hG hbv μ hμ hsq
  refine And.intro (fun M t _ ℓ => ?_) (fun M cs _ ℓ => ?_)
  · exact neutralMap_bentTree_cutByPass (hc := hcC) (hcR := hR) (hcc := hcc) (hcs := hcs) (hrdb := hrdb)
      (hrdadj := hrdadj) hS hF.2.2.2.1 hW hF.1 hparts.1 hparts.2.1 hparts.2.2 hXg
      (fun {_} v => (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocomp (lawsb) v (oadj (lawsb) v)))) hPR M t ℓ
      (LinePlacement.readerTerm_good hroot R'.iso
      (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal hrdS M t ℓ)
  · exact neutralMap_bentCap_cutByPass (hc := hcC) (hcR := hR) (hcc := hcc) (hcs := hcs) (hrdb := hrdb)
      (hrdadj := hrdadj) hS hF.2.2.2.1 hW hF.1 hparts.1 hparts.2.1 hparts.2.2 hXg
      (fun {_} v => (WFPB).ORealized R'.ι (lawsb) (B.Fl.flatConj (ocomp (lawsb) v (oadj (lawsb) v)))) hPR M cs ℓ
      (LinePlacement.readerCup_good hroot R'.iso
      (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal hrdS M cs ℓ)

include rd hδ in
/-- **The block densities at the class corners of cell premises with the projection rule**
(Theorem 15.20 and Lemma 15.24): at class corners passing the vacua, the readers and their mates,
whole-lift scalars with the atoms below them
closed under the paths of their cut readers, the bent trees and caps of the cut charts being neutral
(`BentCornerPartsMem.neutral`), the densities of `BentCornerPartsMem.densitiesAt`. -/
theorem BentCellPremises.cornerDensitiesMem_of (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (B : BentCellPremises cell Np R' X E) {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb) (hR : B.ClassReaders Mb)
    (hcl : B.ClassClosed Mb) (hS : B.ClassScalar Mb)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) :
    B.CornerDensitiesMem hatoms Mb :=
  fun c₀ _ _ _ Pt e he => ⟨Pt.densitiesAt rd hδ hav hsupp hMb hV he (hT c₀ e he) (hR c₀ e he) (hcl c₀ e he)
    (hS c₀ e he).1 (Pt.neutral rd hδ hav hsupp hMb hV he (hT c₀ e he) (hR c₀ e he) (hS c₀ e he).1 hw)⟩

end RNatCell

end Bent

/-- **The cell premises and the corner data at every record frame from the cells** (Section 15,
Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20): cell premises with positions and carriers at
every corner and the projection rule on
the words
of wire letters have the block densities at every corner (`BentCellPremises.cornerDensities_of`). -/
theorem rnatBentInputs_of_cells (hB : RNatBentCells) : RNatBentInputs := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hatoms hav hsupp
  obtain ⟨B, hP, hw⟩ := hB C hs finite roots pair S cell N Np hN R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  exact ⟨B, B.corners_of hP (B.cornerDensities_of rd hδ hav hsupp hatoms hw)⟩

end SymPlGH.Evaluation.Odd.Record
