module

public import SymPlGH.Evaluation.Odd.Record.EntryBentChartCut
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCornerParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberExteriorCut
public import SymPlGH.Evaluation.Odd.Record.OneSlotCharts
public import SymPlGH.Evaluation.Odd.Record.LiveChartTransport
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireGramAct
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireLiftScalar
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transport of a minimal available projection from one live chart at a corner of the bend datum

Lemma 15.17: the one-sided chart at a member, `h Y = Y k`, the support of
the partial trace of `Θ k`, and the action corner; Lemma 15.24 (the type of a piece
at a member, fixed along live transport), Lemma 15.17 (the chart of the whole letter).

At an atom `c₀` of the scalars passing the embedded letters, let `k` be a minimal available projection with
`(c₀ Θ_p) k ≠ 0`. Below the bent Gram of `Θ_p k` lies a minimal available `e` with the kill law
(`Placement.bendAdjoin_transport_support`), and the passed traces of `Θ_p k` and `e Θ_p k` are multiples of `L_k`
(`Placement.bendAdjoin_transport_scalars`). At the candidate member `d = e c₀`, with positions and carriers at the
candidates (`BentCornerPartsMem` for a relation containing the cuts of the corner by the minimal available
projections), the turned pair actions of the host at the types of `d` cut by `d` are lawful
(`bentExterior_cut_laws_member`; `d` passes the vacua as `e` and `c₀` do), realized physically, so their chart has the
powers rule; with the uncut cap Grams and the cut cup Grams of the readers and the dimension count, the one-sided chart
gives the charts at `d` and the right cut `Θ_a r = d Θ_a`
(`WholeLifts.LocalActions.charts_laws_of_uncut_cap`), and the chart gives `(d Θ_p) k = h (d Θ_p)`
(`LocalCharts.exists_rcut_reader_eq_ocut`, `k` a scalar of the whole lifts). The transport from one live chart
(`transport_from_one_live_chart`) then gives `e Θ_p k = Θ_p k` and `e (c₀ Θ_p) = (c₀ Θ_p) k`
(`RNatCell.BentCellPremises.liveChart_transport`: the local transport from the right). The left form follows on the
genuine dual piece through the mates (`RNatCell.BentCellPremises.liveChart_transport_left`).
-/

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


namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The mate of a sum of maps on a letter is the sum of the mates. -/
theorem mateLetter_add' {b : Fin R.letters} (f g : R.OMap [b] [b]) :
    mateLetter laws b (f + g) = mateLetter laws b f + mateLetter laws b g := by
  unfold mateLetter
  rw [SymPlGH.Evaluation.Odd.Record.otensor_add_left, SymPlGH.Evaluation.Odd.Record.otensor_add_right,
    SymPlGH.Evaluation.Odd.Record.ocomp_add_left, SymPlGH.Evaluation.Odd.Record.ocomp_add_right,
    SymPlGH.Evaluation.Odd.Record.ocast_add]

/-- **The mate is injective on bimodule maps** of a letter. -/
theorem eq_of_mateLetter_eq (snake : R.Snake) {b : Fin R.letters} {f g : R.OMap [b] [b]} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) (h : mateLetter laws b f = mateLetter laws b g) : f = g := by
  have h0 : mateLetter laws b (f - g) = 0 := by
    have e := mateLetter_add' (laws := laws) (f - g) g
    rw [sub_add_cancel, h] at e
    exact (add_eq_right.mp e.symm)
  exact sub_eq_zero.mp (eq_zero_of_mateLetter_eq_zero snake (obimod_sub' hf hg) h0)

/-- The one-sided cut relation moves along a cast of the letter. -/
theorem ocut_eq_rcut_ocast_iff {x y : Fin R.letters} (hb : x = y) (M : R.OMap [y] [y]) (e e' : R.Reg → L.K) :
    ocut R e' (ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm M) =
        rcut laws e (ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm M) ↔
      ocut R e' M = rcut laws e M := by
  subst hb
  rfl

/-- A right cut of a cast is zero exactly when the right cut is. -/
theorem rcut_ocast_ne_zero_iff {x y : Fin R.letters} (hb : x = y) (M : R.OMap [y] [y]) (e : R.Reg → L.K) :
    rcut laws e (ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm M) ≠ 0 ↔
      rcut laws e M ≠ 0 := by
  subst hb
  rfl

end RecordDatum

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

open scoped Notation.AvB Notation.SAB

set_option hygiene false in
local notation "EXd" => FrobNewCodes.Placement.bentExterior R' X E (Cw := B.Cw) B.Fl B.hH B.bp B.ξ (rdW) B.hfl
  ((Rb).prod e c₀) (tyM ((Rb).prod e c₀) (hMc e heM)) (B.cornerType hc)

set_option hygiene false in
local notation "XGd" => LegGens.sup (WholeLifts.LiftGen B.Cw.vacua.wholeLifts (EXd).toLocalActions.charts (qB))
  (B.Cw.vacua.VacGen (qB))

set_option maxHeartbeats 1600000

include Np rd hδ in
/-- **The local transport from the right at one live chart** (Lemma 15.17, proof steps 1–4):
at an atom `c₀` of the scalars passing the embedded letters, for a minimal available `k` with `(c₀ Θ_p) k ≠ 0`, there is
a minimal available `e` with `e Θ_p k = Θ_p k` and `e (c₀ Θ_p) = (c₀ Θ_p) k`, given positions and carriers at the
candidate members `e c₀` of the minimal available `e` and the projection rule on the words of wire letters. -/
theorem BentCellPremises.liveChart_transport (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀) {Mc : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    (hMc : ∀ e, RecordDatum.MinimalAvail (Rb) (AvB) e → Mc c₀ ((Rb).prod e c₀))
    {tyM : ∀ d, Mc c₀ d → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerPartsMem B c₀ hc Mc tyM)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (p : Fin (Ib).datum.slotMatePieces) {k : (Rb).Reg → (Ib).L.K} (hk : RecordDatum.MinimalAvail (Rb) (AvB) k)
    (hlive : rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) ≠ 0) :
    ∃ e, RecordDatum.MinimalAvail (Rb) (AvB) e ∧
      ocut (Rb) e (rcut (lawsb) k (rdW p)) = rcut (lawsb) k (rdW p) ∧
      ocut (Rb) e (ocut (Rb) c₀ (rdW p)) = rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) := by
  have hk' : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hP := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcup_r := Np.bendAdjoin_realized_ocup R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcapR := Np.bendAdjoin_realized_ocap R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hΘR := Np.bendAdjoin_realized_wireSmReader R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false
    hwire p
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hbends : (Rb).StandardBends := adjoinWire_standardBends (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs
      (Eb).readerL) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hri : ∀ a, ocomp (lawsb) (rdW a) (rdW a) = rdW a := fun a =>
    wireSmReader_idem (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hra : ∀ a, oadj (lawsb) (rdW a) = rdW a := fun a =>
    wireSmReader_adj (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hc₀C : (Rb).IsCentral c₀ := hc.1.1.1
  have hc₀s : (Rb).star c₀ = c₀ := hc.2.1
  have hc₀c : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  have hpass : ocut (Rb) c₀ (rdW p) = rcut (lawsb) c₀ (rdW p) :=
    ocut_eq_rcut_of_letterCentralOn hc.1.1 (fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨_, rfl⟩) (rdW p)
      (hrdb p)
  obtain ⟨hkc, hkk⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hk.1
  have hkAct : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
      (fun a => X.L.complexEmbedding (k a)) := hk.1.2.2.resolve_left fun h =>
    hk.2.1 (funext fun i => X.L.complexEmbedding.injective ((congrFun h i).trans (map_zero _).symm))
  have hlive' : rcut (lawsb) k (rdW p) ≠ 0 := fun h0 =>
    hlive ((rcut_ocut (lawsb) hc₀C k (rdW p)).trans ((congrArg (ocut (Rb) c₀) h0).trans (ocut_zero _)))
  -- the support of `Θ_p k` and the scalar tests at `k`
  obtain ⟨e, heM, hsuppE⟩ := FrobNewCodes.Placement.bendAdjoin_transport_support R' Np cell.xfer cell.roots C cell.conj
    cell.keep X E rd hP hcup_r finite hsnake (hrdb p) hΘR hkc hkAct hlive'
  obtain ⟨⟨β, hg⟩, μ, hg'⟩ := FrobNewCodes.Placement.bendAdjoin_transport_scalars R' Np cell.xfer cell.roots C
    cell.conj cell.keep X E rd hP hcapR finite hsnake hbends (hrdb p) (hri p) (hra p) hΘR hk heM.1
  obtain ⟨hec, hee⟩ := FrobNewCodes.Placement.bendAvail_centralIdem heM.1
  have heAct : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
      (fun a => X.L.complexEmbedding (e a)) := heM.1.2.2.resolve_left fun h =>
    heM.2.1 (funext fun i => X.L.complexEmbedding.injective ((congrFun h i).trans (map_zero _).symm))
  -- the chart at the candidate member `e c₀`
  have hchart : ocut (Rb) ((Rb).prod e c₀) (rdW p) ≠ 0 →
      (∃ r, (Rb).IsCentral r ∧ (Rb).prod r r = r ∧ rcut (lawsb) r (rdW p) = ocut (Rb) ((Rb).prod e c₀) (rdW p)) ∧
      (∃ h, (Rb).IsCentral h ∧ (Rb).prod h h = h ∧
        rcut (lawsb) k (ocut (Rb) ((Rb).prod e c₀) (rdW p)) = ocut (Rb) h (ocut (Rb) ((Rb).prod e c₀) (rdW p))) := by
    intro _
    have hX := WireCell.record_laws B.hC
    have hW := WireCell.lifts_laws B.hC
    have hdI : (Rb).IsCentralIdem ((Rb).prod e c₀) := prod_central_idem (lawsb) ⟨hec, hee⟩ ⟨hc₀C, hc₀c⟩
    have hdC := hdI.1
    have hdd := hdI.2
    have hds : (Rb).star ((Rb).prod e c₀) = (Rb).prod e c₀ := star_eq_of_centralIdem (lawsb) hdC hdd
    have hdc₀ : (Rb).prod ((Rb).prod e c₀) c₀ = (Rb).prod e c₀ := by rw [(Rb).prod_assoc (lawsb), hc₀c]
    -- the candidate passes the vacua
    have heV : ∀ v, ocut (Rb) e (B.Cw.vacua.e v) = rcut (lawsb) e (B.Cw.vacua.e v) := fun v =>
      RecordVacua.ocut_e_eq_rcut_of_projRule B.Fl hw hec hee
        (LinePlacement.realized_flatConj hP R'.iso (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal
          (FrobNewCodes.Placement.bendAdjoin_realized_ocut_oid R' Np cell.xfer cell.roots C cell.conj cell.keep X E
            rd heAct)) v
    have hdV : ∀ v, ocut (Rb) ((Rb).prod e c₀) (B.Cw.vacua.e v) = rcut (lawsb) ((Rb).prod e c₀) (B.Cw.vacua.e v) :=
      fun v => RecordDatum.ocut_eq_rcut_prod hec hc₀C (heV v) (B.hcV c₀ hc v)
    -- the lawful cut actions at the candidate
    have hlv := Pt.hlive ((Rb).prod e c₀) (hMc e heM)
    have hE : ((EXd).cut ((Rb).prod e c₀)).Laws :=
      FrobNewCodes.Placement.bentExterior_cut_laws_member B.hC B.hbp B.hbpw hdC hdV hdd hdc₀ hrdb hri B.hrdV hlv
        (B.prod_inc_cornerType hc) Pt.hzl Pt.hzz (B.cornerInc_letterCentral hc) (B.cornerInc_idem hc) Pt.hsum
        Pt.hzw (B.cornerInc_prod hc) (Pt.K _ (hMc e heM)) (Pt.ρL _ (hMc e heM)) (Pt.ρR _ (hMc e heM))
        (Pt.hcar _ (hMc e heM))
    have hrdc : B.Cw.vacua.Readers (fun a => ocut (Rb) ((Rb).prod e c₀) (rdW a)) :=
      RecordVacua.readers_cutReaders hX hdC hdV B.hrdV hrdb
    have hrdbc : ∀ a, (Rb).OBimod (lawsb) (ocut (Rb) ((Rb).prod e c₀) (rdW a)) := fun a => obimod_ocut hdC (hrdb a)
    -- the physical realization and the powers rule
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
    have hparts := Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav
      hsupp false hwire
    have hl : ∀ a, OPhys (lawsb) (PFB) ((EXd).lact a) := fun a =>
      FrobNewCodes.Placement.ophys_bentExterior_lact cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
        hcap' hrd hFφ B.hbp_p B.hξ a
    have hr : ∀ a, OPhys (lawsb) (PFB) ((EXd).ract a) := fun a =>
      FrobNewCodes.Placement.ophys_bentExterior_ract cell.xfer cell.roots C cell.conj cell.keep hparts.1 B.hPV hcap
        hcap' hrd hFφ B.hbp_p B.hξ a
    have hrr : ∀ a, ocomp (lawsb) (rdW a) ((EXd).ract a) = (EXd).ract a :=
      FrobNewCodes.Placement.bentExterior_ract_reader hri
    have hb0 : ∀ v, B.Cw.vacua.sqrtb v ≠ 0 := fun v => WireCell.root_ne_zero B.hC v
    have hl' : ∀ a, (Rb).OBimod (lawsb) ((EXd).lact a) := fun a => (hl a).1
    have hr' : ∀ a, (Rb).OBimod (lawsb) ((EXd).ract a) := fun a => (hr a).1
    have hXg : PhysicalGens (PFB) (XGd) :=
      RecordVacua.ExteriorActions.physicalGens_charts hparts.1 B.hPV hb0 hl hr hcup (fun a => (hrd a).2.1)
    have hAg := actual_gens_sup B.Cw.vacua.wholeLifts (EXd).toLocalActions.charts (CLB) (B.Cw.vacua.VacGen (qB))
    have hpow0 := fun a => hpow_ocut (lawsb) hdC hds hdd (RecordVacua.ExteriorActions.obimod_chart_of_actions hl' hr' a)
      (B.Cw.vacua.wholeLifts.hpow_of_chart (EXd).toLocalActions.charts (fun a => hAg.chart a) (fun a => hAg.chart_adj a)
        hparts.1 hparts.2.1 hparts.2.2 hXg a)
    have hΛ := RecordVacua.ExteriorActions.toLocalActions_laws hX B.hC.cupCap hrdc hrdbc hE
    have hpowΛ : ∀ a, ∃ n m, n < m ∧ ∃ c : (Ib).L.K, c ≠ 0 ∧
        atUnit ((Rb).regAlgebra (lawsb)) (ocomp (lawsb)
          (oadj (lawsb) (((EXd).cut ((Rb).prod e c₀)).toLocalActions.chart a))
          (((EXd).cut ((Rb).prod e c₀)).toLocalActions.chart a)) ^ m =
        c • atUnit ((Rb).regAlgebra (lawsb)) (ocomp (lawsb)
          (oadj (lawsb) (((EXd).cut ((Rb).prod e c₀)).toLocalActions.chart a))
          (((EXd).cut ((Rb).prod e c₀)).toLocalActions.chart a)) ^ n := by
      intro a
      have hch : ((EXd).cut ((Rb).prod e c₀)).toLocalActions.chart a =
          ocut (Rb) ((Rb).prod e c₀) ((EXd).charts.chart a) :=
        RecordVacua.ExteriorActions.cut_chart hdC hdd hrdb hri hl' hr' hrr hE a
      rw [hch]
      exact hpow0 a
    -- the Grams of the readers: the cut cup and the uncut cap
    have hGp : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (pieceCup (lawsb) (rdW) a)) =
        (B.Cw.dB : X.L.K) • B.gramP hk' a := fun a => by
      rw [show pieceCup (lawsb) (rdW) a =
          adjoinWireMap (Wb) [] _ (pieceCup (Ib).laws ((Ib).datum.smReader (Ib).laws) a) from
        pieceCup_adjoinWire_map (Ib).laws (Wb) (hWb) ((Ib).datum.smReader (Ib).laws) a]
      exact (gramValue_adjoinWire_map (Ib).laws (Wb) (hWb)
        (WholeLifts.obimod_pieceCup (fun a => (Ib).datum.obimod_smReader (Ib).laws a) a)).trans
          (B.gram_spec hk' a).2.2.1
    have hGq : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (oadj (lawsb) (pieceCap (lawsb) (rdW) a))) =
        (B.Cw.dB : X.L.K) • B.gramQ hk' a := fun a => by
      have hκ := WholeLifts.obimod_pieceCap (fun a => (Ib).datum.obimod_smReader (Ib).laws a) a
      rw [show pieceCap (lawsb) (rdW) a =
          adjoinWireMap (Wb) _ [] (pieceCap (Ib).laws ((Ib).datum.smReader (Ib).laws) a) from
        pieceCap_adjoinWire_map (Ib).laws (Wb) (hWb) ((Ib).datum.smReader (Ib).laws) a]
      erw [← adjoinWire_map_oadj (Ib).laws (hWb)]
      exact (gramValue_adjoinWire_map (Ib).laws (Wb) (hWb) (obimod_oadj (Ib).laws hκ)).trans (B.gram_spec hk' a).2.2.2
    have hpaI : ∀ a, (Rb).IsCentralIdem ((Rb).prod ((Rb).prod e c₀) (B.gramP hk' a)) := fun a =>
      prod_central_idem (lawsb) hdI (B.gram_spec hk' a).1
    have hp : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
        (pieceCup (lawsb) (fun i => ocut (Rb) ((Rb).prod e c₀) (rdW i)) a)) =
        (B.Cw.dB : (Ib).L.K) • (Rb).prod ((Rb).prod e c₀) (B.gramP hk' a) := fun a => by
      have e1 : pieceCup (lawsb) (fun i => ocut (Rb) ((Rb).prod e c₀) (rdW i)) a =
          ocut (Rb) ((Rb).prod e c₀) (pieceCup (lawsb) (rdW) a) := by
        show ocomp (lawsb) (otensor (lawsb) (ocut (Rb) ((Rb).prod e c₀) (rdW a)) (oid (lawsb) [(Rb).dual (baseW a)]))
          (ocup (lawsb) (baseW a)) = _
        erw [otensor_ocut_left (lawsb) hdC, ← ocut_ocomp]
        rfl
      erw [e1, gramValue_ocut hdC hds hdd (WholeLifts.obimod_pieceCup hrdb a), hGp, (Rb).prod_smul_right]
      rfl
    have hle : ∀ a, (Rb).prod ((Rb).prod ((Rb).prod e c₀) (B.gramP hk' a))
        ((WireCell.lifts B.Cw).inc ((((EXd).cut ((Rb).prod e c₀)).toLocalActions).ty a)) =
        (Rb).prod ((Rb).prod e c₀) (B.gramP hk' a) := fun a => by
      have hinc : (Rb).prod ((Rb).prod e c₀) ((WireCell.lifts B.Cw).inc
          ((((EXd).cut ((Rb).prod e c₀)).toLocalActions).ty a)) = (Rb).prod e c₀ :=
        RecordDatum.RecordVacua.prod_inc_cornerTy hlv
          (FrobNewCodes.Placement.prod_inc_of_below (B.prod_inc_cornerType hc) hdc₀) a
      erw [(Rb).prod_assoc (lawsb), prod_comm_of_central (B.gram_spec hk' a).1.1, ← (Rb).prod_assoc (lawsb), hinc]
    obtain ⟨hChL, hr2⟩ := RecordDatum.WholeLifts.LocalActions.charts_laws_of_uncut_cap hW hsnake hbends hrdb hri hra hdC
      hdd hΛ hpowΛ (fun a => rfl) (fun a => (hpaI a).2) (fun a => (B.gram_spec hk' a).2.1.1)
      (fun a => (B.gram_spec hk' a).2.1.2) hp hGq
      (fun a => WireCell.trace_ocut_proj_of_le B.hC hsnake hbends _ (hpaI a).1 (hle a))
    have hRd : (WireCell.lifts B.Cw).ReaderLaws (fun i => ocut (Rb) ((Rb).prod e c₀) (rdW i)) :=
      RecordVacua.wholeLifts_readerLaws B.hY _ hrdbc hrdc
    have hkS : (WireCell.lifts B.Cw).Scalar k :=
      FrobNewCodes.Placement.bendAdjoin_lifts_scalar_of_avail R' Np cell.xfer cell.roots C cell.conj cell.keep X E rd
        hP B.hC B.Fl hw B.hreal hk.1
    refine ⟨⟨_, (LocalCharts.capGram_eq hW hrdbc p).1, hChL.rightSupp_idem p, hr2 p⟩, ?_⟩
    obtain ⟨h, hh, -, hhh, heq⟩ := LocalCharts.exists_rcut_reader_eq_ocut hChL hW hsnake hRd hrdbc p hkS hkk
    exact ⟨h, hh.1, hhh, heq⟩
  obtain ⟨h1, h2⟩ := transport_from_one_live_chart hsnake hbends (hrdb p) (hri p) (hra p) hec hee heM.2.1 hkc hkk
    hc₀C hc₀c hpass hlive hsuppE hg hg' hchart
  exact ⟨e, heM, h1, h2⟩

include Np rd hδ in
/-- **The local transport from the left at one live chart** (Lemma 15.17, step 4 on the genuine dual piece): for a
minimal available `e` with `e (c₀ Θ_p) ≠ 0`, there is a minimal available `k` with `e (c₀ Θ_p) = (c₀ Θ_p) k`. The mate
of `c₀ Θ_p` is the cut reader of the dual piece, `e (c₀ Θ_p)` has mate `(c₀ Θ_p)^∨ e ≠ 0`, the transport from the right
at the dual piece gives `k (c₀ Θ_p)^∨ = (c₀ Θ_p)^∨ e`, and taking mates back gives the claim. -/
theorem BentCellPremises.liveChart_transport_left (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀) {Mc : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    (hMc : ∀ e, RecordDatum.MinimalAvail (Rb) (AvB) e → Mc c₀ ((Rb).prod e c₀))
    {tyM : ∀ d, Mc c₀ d → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT} (Pt : BentCornerPartsMem B c₀ hc Mc tyM)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (p : Fin (Ib).datum.slotMatePieces) {e : (Rb).Reg → (Ib).L.K} (heM : RecordDatum.MinimalAvail (Rb) (AvB) e)
    (hlive : ocut (Rb) e (ocut (Rb) c₀ (rdW p)) ≠ 0) :
    ∃ k, RecordDatum.MinimalAvail (Rb) (AvB) k ∧
      ocut (Rb) e (ocut (Rb) c₀ (rdW p)) = rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) := by
  have hk' : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hc₀C : (Rb).IsCentral c₀ := hc.1.1.1
  have hA : (Rb).OBimod (lawsb) (ocut (Rb) c₀ (rdW p)) := obimod_ocut hc₀C (hrdb p)
  obtain ⟨hec, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem heM.1
  obtain ⟨p', hb, hm⟩ := exists_mate_cutWireSmReaders (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs
      (Eb).readerL) (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL)
    (X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs (Eb).readerL) ((Eb).readerCount_pos hk') hc.1.1 (Rb).unit p
  have hm' : ocut (Rb) c₀ (rdW p') = ocast (Rb) (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
      (mateLetter (lawsb) (baseW p) (ocut (Rb) c₀ (rdW p))) :=
    (ocut_unit (lawsb) _).symm.trans (hm.trans (ocut_unit (lawsb) _))
  have hmate_e : mateLetter (lawsb) (baseW p) (ocut (Rb) e (ocut (Rb) c₀ (rdW p))) =
      rcut (lawsb) e (mateLetter (lawsb) (baseW p) (ocut (Rb) c₀ (rdW p))) := mateLetter_ocut hec hA
  have hlive' : rcut (lawsb) e (ocut (Rb) c₀ (rdW p')) ≠ 0 := by
    intro h0
    rw [hm'] at h0
    have h1 : rcut (lawsb) e (mateLetter (lawsb) (baseW p) (ocut (Rb) c₀ (rdW p))) = 0 := by
      by_contra hne
      exact (rcut_ocast_ne_zero_iff hb _ e).mpr hne h0
    exact hlive (eq_zero_of_mateLetter_eq_zero hsnake (obimod_ocut hec hA) (hmate_e.trans h1))
  obtain ⟨k, hkM, -, hT⟩ := B.liveChart_transport rd hδ hav hsupp hc hMc Pt hw p' heM hlive'
  obtain ⟨hkc, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hkM.1
  rw [hm'] at hT
  have hT' := (ocut_eq_rcut_ocast_iff hb _ e k).mp hT
  refine ⟨k, hkM, eq_of_mateLetter_eq hsnake (obimod_ocut hec hA) (obimod_rcut hkc hA) ?_⟩
  exact hmate_e.trans (hT'.symm.trans (mateLetter_rcut hkc hA).symm)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
