module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentLiveChartSlot

/-!
# The whole transports through every piece, from the transports at the reading atoms

At a cell of the bend datum, fix an atom `c₀` of the scalars passing the embedded letters and the
projection `Θ` of a piece.

* The transport from the left at a slot piece establishes, for a minimal available `h` with
  `h(c₀Θ) ≠ 0`, a minimal available `k` with `hΘk = hΘ` on the whole piece, not only on the piece cut
  by `c₀` (`BentCellPremises.slotTransport_left_whole`).
* For every piece, slot piece or dual piece, a live cut at the atom gives a whole transport on each
  side (`BentCellPremises.piece_whole_transports`): for a minimal available `k` with `(c₀Θ)k ≠ 0` some
  minimal available `e` has `e(Θk) = Θk`, and for a minimal available `h` with `h(c₀Θ) ≠ 0` some
  minimal available `k` has `h(Θk) = hΘ`. At a dual piece both follow from those at its slot piece
  through the mate, the reader of the dual piece being the mate of the reader of the slot piece; the
  mate exchanges the two sides.

With the reading atoms covering every piece, these are the two halves of the transport through the
whole pieces.

Paper: Lemma 15.17(d); Section 15.12, Step 9.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open CategoryTheory
open SymPlGH.Evaluation.Odd.Record
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : SymPlGH.Evaluation.Odd.Record.RecordDatum L} {laws : R.Laws}

/-- **A left cut fixes a map exactly when the right cut fixes its mate.** -/
theorem ocut_eq_self_mate_iff (snake : R.Snake) {b x : Fin R.letters} (hb : x = R.dual b) {A : R.OMap [b] [b]}
    (hA : R.OBimod laws A) {A' : R.OMap [x] [x]}
    (hA' : A' = ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b A))
    {e : R.Reg → L.K} (he : R.IsCentral e) :
    ocut R e A = A ↔ rcut laws e A' = A' := by
  subst hb
  subst hA'
  show _ ↔ rcut laws e (mateLetter laws b A) = mateLetter laws b A
  rw [← mateLetter_ocut he hA]
  constructor
  · intro h
    rw [h]
  · intro h
    exact eq_of_mateLetter_eq snake (obimod_ocut he hA) hA h

/-- **The left cut of a mate is the mate of the right cut**, through a cast of the letter. -/
theorem ocut_mate_cast' {b x : Fin R.letters} (hb : x = R.dual b) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    {h : R.Reg → L.K} (hh : R.IsCentral h) :
    ocut R h (ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b Θ)) =
      ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
        (mateLetter laws b (rcut laws h Θ)) := by
  subst hb
  show ocut R h (mateLetter laws b Θ) = mateLetter laws b (rcut laws h Θ)
  rw [mateLetter_rcut hh hΘ]

end RecordDatum

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

set_option hygiene false in
local notation "Eb" => E

set_option hygiene false in
local notation "Ib" => X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL (Eb).readerLaws

set_option hygiene false in
local notation "Wb" => SymPlGH.Evaluation.Odd.Record.RecordDatum.WireLetters.toBend
  (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL) (X.fusedWireSys (Eb).srt (Eb).rs (Eb).readerL false)

set_option hygiene false in
local notation "hWb" => SymPlGH.Evaluation.Odd.Record.RecordDatum.WireLetters.Laws.toBend
  (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL) (X.fusedWire_lawsSys (Eb).srt (Eb).rs (Eb).readerL false)

set_option hygiene false in
local notation "WFPB" => Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "baseW" => (wemb ∘ (Ib).datum.smBase : Fin (Ib).datum.slotMatePieces → Fin (Rb).letters)

set_option hygiene false in
local notation "rdW" => SymPlGH.Evaluation.Odd.Record.RecordDatum.wireSmReader (Wb) (Ib).laws

variable {cell Np R' X E}

set_option hygiene false in
local notation "AvB" => FrobNewCodes.Placement.bendAvail R' Np cell.xfer cell.roots C cell.conj cell.keep X E

set_option hygiene false in
local notation "SAB" => ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb))

set_option maxHeartbeats 800000 in
include Np rd hδ in
/-- **The whole transport from the left at a slot piece**: at an atom `c₀`, for a minimal available `h`
with `h(c₀Θ) ≠ 0` there is a minimal available `k` with `hΘk = hΘ` on the whole piece and
`h(c₀Θ) = (c₀Θ)k`, given the data of the piece at the candidates `e c₀`. The mate `Θ^∨ h` of `hΘ` has a
minimal available `k` below its left support with the kill law, and passed traces multiples of `L_h`; the
chart at `h c₀` gives through the mates the local equation, so `k Θ^∨ h = Θ^∨ h`, that is `hΘk = hΘ`. The
transport from the right at `k` gives `e(c₀Θ) = (c₀Θ)k`, and `he ≠ 0` forces `e = h`.

The proof is that of `BentCellPremises.slotTransport_left`, keeping the whole equation `hΘk = hΘ` it
establishes on the way. -/
theorem BentCellPremises.slotTransport_left_whole (hav : ComplexRecordData.MinimalAvailableProj
      (C := X.complexData) ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (p : Fin (Ib).datum.slotMatePieces)
    (hS : ∀ e, MinimalAvail (Rb) (AvB) e → B.SlotPartsAt hc ((Rb).prod e c₀) p)
    {h : (Rb).Reg → (Ib).L.K} (hh : MinimalAvail (Rb) (AvB) h)
    (hlive : ocut (Rb) h (ocut (Rb) c₀ (rdW p)) ≠ 0) :
    ∃ k, MinimalAvail (Rb) (AvB) k ∧
      rcut (lawsb) k (ocut (Rb) h (rdW p)) = ocut (Rb) h (rdW p) ∧
      ocut (Rb) h (ocut (Rb) c₀ (rdW p)) = rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) := by
  have hk' : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hP := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcup_r := Np.bendAdjoin_realized_ocup R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcapR := Np.bendAdjoin_realized_ocap R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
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
  have hc₀c : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  obtain ⟨hhc, hhh⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hh.1
  have hhAct : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R'
      (fun a => X.L.complexEmbedding (h a)) := hh.1.2.2.resolve_left fun h0 =>
    hh.2.1 (funext fun i => X.L.complexEmbedding.injective ((congrFun h0 i).trans (map_zero _).symm))
  -- the dual piece, read by the mate
  have hpI := X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs (Eb).readerL
  have hposI : ∀ a, 0 < (Ib).datum.readerCount a := (Eb).readerCount_pos hk'
  have hb := SymPlGH.Evaluation.Odd.Record.RecordDatum.wemb_smBase_smDualPiece (W := Wb) hposI hpI.1 p
  have hq := SymPlGH.Evaluation.Odd.Record.RecordDatum.wireSmReader_smDualPiece (Ib).laws (hWb)
    (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
    (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) hpI hposI p
  have hΘqR := Np.bendAdjoin_realized_wireSmReader R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp
    false hwire ((Ib).datum.smDualPiece hpI.1 p)
  -- `V = Θ^∨ h` is the mate of `h Θ`
  have hA2 : rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)) =
      ocast (Rb) (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
        (mateLetter (lawsb) (baseW p) (ocut (Rb) h (rdW p))) := by
    erw [hq]
    exact SymPlGH.Evaluation.Odd.Record.RecordDatum.rcut_mate_cast hb (hrdb p) hhc
  have hhΘ : ocut (Rb) h (rdW p) ≠ 0 := fun h0 => hlive (by
    erw [SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_ocut_comm (lawsb) hhc, h0, ocut_zero])
  have hV0 : rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)) ≠ 0 :=
    (SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_ne_zero_mate_iff (laws := lawsb) hsnake hb (hrdb p) hq
      hhc).mp hhΘ
  obtain ⟨k, hkM, hkill⟩ := FrobNewCodes.Placement.bendAdjoin_transport_support R' Np cell.xfer cell.roots C cell.conj
    cell.keep X E rd hP hcup_r finite hsnake (hrdb _) hΘqR hhc hhAct hV0
  obtain ⟨⟨β, hg⟩, μ, hg'⟩ := FrobNewCodes.Placement.bendAdjoin_transport_scalars R' Np cell.xfer cell.roots C
    cell.conj cell.keep X E rd hP hcapR finite hsnake hbends (hrdb _) (hri _) (hra _) hΘqR hh hkM.1
  obtain ⟨hkc, hkk⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hkM.1
  have hhA : (Rb).OBimod (lawsb) (ocut (Rb) h (rdW p)) := obimod_ocut hhc (hrdb p)
  -- `V c₀` is the mate of `d Θ` with `d = h c₀`
  have hA3 : rcut (lawsb) c₀ (rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p))) =
      ocast (Rb) (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
        (mateLetter (lawsb) (baseW p) (ocut (Rb) ((Rb).prod h c₀) (rdW p))) := by
    erw [rcut_rcut hhc hc₀C, hq]
    exact SymPlGH.Evaluation.Odd.Record.RecordDatum.rcut_mate_cast hb (hrdb p)
      (prod_central_idem (lawsb) ⟨hhc, hhh⟩ ⟨hc₀C, hc₀c⟩).1
  have hdA : (Rb).OBimod (lawsb) (ocut (Rb) ((Rb).prod h c₀) (rdW p)) :=
    obimod_ocut (prod_central_idem (lawsb) ⟨hhc, hhh⟩ ⟨hc₀C, hc₀c⟩).1 (hrdb p)
  have hVi : ocomp (lawsb) (rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)))
      (rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p))) =
      rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)) := rcut_idem_of_idem (hrdb _) (hri _) hhc hhh
  have hVa : oadj (lawsb) (rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p))) =
      rcut (lawsb) h (rdW ((Ib).datum.smDualPiece hpI.1 p)) := by
    erw [oadj_rcut hhc _ (hrdb _).2.2, star_eq_of_centralIdem (lawsb) hhc hhh, hra]
  have hfix := global_of_local_right_cut hsnake hbends (obimod_rcut hhc (hrdb _)) hVi hVa hkc hkk hc₀C hc₀c
    (fun h0 => hkM.2.1 (hkill k hkc hkk hkk h0))
    ((SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_ne_zero_mate_iff (laws := lawsb) hsnake hb hhA hA2 hc₀C).mp (by
      erw [SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_ocut_comm (lawsb) hc₀C]
      exact hlive)) hg hg' (by
      intro hn
      have hn' := (SymPlGH.Evaluation.Odd.Record.RecordDatum.rcut_ne_zero_mate_iff (laws := lawsb) hsnake hb hdA hA3
        hkc).mpr hn
      have hd0 : ocut (Rb) ((Rb).prod h c₀) (rdW p) ≠ 0 := fun h0 => hn' (by rw [h0, rcut_zero_right])
      obtain ⟨-, h', hh'c, hh'h, heq⟩ := B.slotChart rd hδ hav hsupp hc hw p hh.1 hh.2.1 (hS h hh) hkM.1 hd0
      exact ⟨h', hh'c, hh'h,
        (SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_eq_rcut_mate_iff (laws := lawsb) hsnake hb hdA hA3 hh'c
          hkc).mp heq.symm⟩)
  -- so `h Θ k = h Θ`
  have hfix' : rcut (lawsb) k (ocut (Rb) h (rdW p)) = ocut (Rb) h (rdW p) :=
    (SymPlGH.Evaluation.Odd.Record.RecordDatum.rcut_eq_self_mate_iff (laws := lawsb) hsnake hb hhA hA2 hkc).mpr hfix
  have hcomm : rcut (lawsb) k (ocut (Rb) h (ocut (Rb) c₀ (rdW p))) = ocut (Rb) h (ocut (Rb) c₀ (rdW p)) := by
    erw [SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_ocut_comm (lawsb) hhc, rcut_ocut (lawsb) hc₀C, hfix']
  have hl2 : rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) ≠ 0 := fun h0 => hlive
    (hcomm.symm.trans ((rcut_ocut (lawsb) hhc k _).trans ((congrArg (ocut (Rb) h) h0).trans (ocut_zero _))))
  obtain ⟨e, heM, -, heq⟩ := B.slotTransport_right rd hδ hav hsupp hc hw p hS hkM hl2
  have hhe : h = e := SymPlGH.Evaluation.Odd.Record.RecordDatum.MinimalAvail.eq_of_prod_ne_zero (lawsb)
    (fun z hz => FrobNewCodes.Placement.bendAvail_centralIdem hz)
    (fun x y hx hy => FrobNewCodes.Placement.bendAvail_prod hx hy) hh heM (by
      intro h0
      exact hlive (hcomm.symm.trans ((rcut_ocut (lawsb) hhc k _).trans ((congrArg (ocut (Rb) h) heq.symm).trans
        ((ocut_ocut (lawsb) h e _).trans ((congrArg (fun z => ocut (Rb) z (ocut (Rb) c₀ (rdW p))) h0).trans
          (ocut_zero_left _)))))))
  refine ⟨k, hkM, hfix', ?_⟩
  rw [hhe]
  exact heq

set_option maxHeartbeats 800000 in
include Np rd hδ in
/-- **The whole transports through every piece from a live cut at an atom**: at an atom `c₀`, given the
data of the slot pieces at the candidates `e c₀`, for every piece with projection `Θ`, slot piece or dual
piece,
* for a minimal available `k` with `(c₀Θ)k ≠ 0` some minimal available `e` has `e(Θk) = Θk`;
* for a minimal available `h` with `h(c₀Θ) ≠ 0` some minimal available `k` has `h(Θk) = hΘ`.
At a slot piece these are the whole transports from the right and from the left. A dual piece is read by
the mate of the reader of its slot piece, and the mate exchanges the two sides. -/
theorem BentCellPremises.piece_whole_transports (hav : ComplexRecordData.MinimalAvailableProj
      (C := X.complexData) ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f))
    (hS : ∀ e, MinimalAvail (Rb) (AvB) e → ∀ (b : Fin (Ib).datum.letters)
      (j : Fin ((Ib).datum.readerCount b)), B.SlotPartsAt hc ((Rb).prod e c₀) ((Ib).datum.smPieceAt b (some j)))
    (p : Fin (Ib).datum.slotMatePieces) :
    (∀ k, MinimalAvail (Rb) (AvB) k → rcut (lawsb) k (ocut (Rb) c₀ (rdW p)) ≠ 0 →
      ∃ e, MinimalAvail (Rb) (AvB) e ∧ ocut (Rb) e (rcut (lawsb) k (rdW p)) = rcut (lawsb) k (rdW p)) ∧
    (∀ h, MinimalAvail (Rb) (AvB) h → ocut (Rb) h (ocut (Rb) c₀ (rdW p)) ≠ 0 →
      ∃ k, MinimalAvail (Rb) (AvB) k ∧ ocut (Rb) h (rcut (lawsb) k (rdW p)) = ocut (Rb) h (rdW p)) := by
  have hk' : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hposI : ∀ a, 0 < (Ib).datum.readerCount a := (Eb).readerCount_pos hk'
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hc₀C : (Rb).IsCentral c₀ := hc.1.1.1
  rcases (Ib).datum.smPiece_cases hposI p with ⟨b, j, rfl⟩ | ⟨b, j, rfl⟩
  · refine ⟨fun k hk hr => ?_, fun h hh hl => ?_⟩
    · obtain ⟨e, heM, heq, -⟩ := B.slotTransport_right rd hδ hav hsupp hc hw _ (fun e he => hS e he b j) hk hr
      exact ⟨e, heM, heq⟩
    · obtain ⟨hhc, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hh.1
      obtain ⟨k, hkM, hfix, -⟩ := BentCellPremises.slotTransport_left_whole rd hδ hav hsupp B hc hw _ (fun e he => hS e he b j) hh hl
      exact ⟨k, hkM, (rcut_ocut (lawsb) hhc k _).symm.trans hfix⟩
  · have hpI := X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs (Eb).readerL
    have hdual : (Ib).datum.smDualPiece hpI.1 ((Ib).datum.smPieceAt b (some j)) = (Ib).datum.smMateAt b j :=
      dualOfMates_pieceAt (Ib).datum.smBase_pieceAt (Ib).datum.smPieceAt_injective hpI.1 b j
    rw [← hdual]
    have hb := SymPlGH.Evaluation.Odd.Record.RecordDatum.wemb_smBase_smDualPiece (W := Wb) hposI hpI.1
      ((Ib).datum.smPieceAt b (some j))
    have hq := SymPlGH.Evaluation.Odd.Record.RecordDatum.wireSmReader_smDualPiece (Ib).laws (hWb)
      (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) hpI hposI ((Ib).datum.smPieceAt b (some j))
    -- the dual piece cut by the atom is the mate of the slot piece cut by the atom
    have hA' : ocut (Rb) c₀ (rdW ((Ib).datum.smDualPiece hpI.1 ((Ib).datum.smPieceAt b (some j)))) =
        ocast (Rb) (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
          (mateLetter (lawsb) (baseW ((Ib).datum.smPieceAt b (some j)))
            (ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j))))) := by
      erw [hq]
      refine SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_mate_cast hb (hrdb _) hc₀C ?_
      exact ocut_eq_rcut_of_letterCentralOn hc.1.1 (fun x hx => by
          rw [List.mem_singleton.mp hx]
          exact ⟨_, hb⟩) _ (obimod_mateLetter (hrdb _))
    have hA : (Rb).OBimod (lawsb) (ocut (Rb) c₀ (rdW ((Ib).datum.smPieceAt b (some j)))) :=
      obimod_ocut hc₀C (hrdb _)
    refine ⟨fun k hk hr => ?_, fun h hh hl => ?_⟩
    · -- from the left at the slot piece
      obtain ⟨hkc, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hk.1
      have hl0 := (SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_ne_zero_mate_iff (laws := lawsb) hsnake hb hA hA'
        hkc).mpr hr
      obtain ⟨k₂, hk₂, hfix, -⟩ := BentCellPremises.slotTransport_left_whole rd hδ hav hsupp B hc hw _ (fun e he => hS e he b j) hk hl0
      obtain ⟨hk₂c, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hk₂.1
      have hM : rcut (lawsb) k (rdW ((Ib).datum.smDualPiece hpI.1 ((Ib).datum.smPieceAt b (some j)))) =
          ocast (Rb) (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
            (mateLetter (lawsb) (baseW ((Ib).datum.smPieceAt b (some j)))
              (ocut (Rb) k (rdW ((Ib).datum.smPieceAt b (some j))))) := by
        erw [hq]
        exact SymPlGH.Evaluation.Odd.Record.RecordDatum.rcut_mate_cast hb (hrdb _) hkc
      exact ⟨k₂, hk₂, (SymPlGH.Evaluation.Odd.Record.RecordDatum.rcut_eq_self_mate_iff (laws := lawsb) hsnake hb
        (obimod_ocut hkc (hrdb _)) hM hk₂c).mp hfix⟩
    · -- from the right at the slot piece
      obtain ⟨hhc, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem hh.1
      have hr0 := (SymPlGH.Evaluation.Odd.Record.RecordDatum.rcut_ne_zero_mate_iff (laws := lawsb) hsnake hb hA hA'
        hhc).mpr hl
      obtain ⟨e, heM, heq, -⟩ := B.slotTransport_right rd hδ hav hsupp hc hw _ (fun e he => hS e he b j) hh hr0
      obtain ⟨hec, -⟩ := FrobNewCodes.Placement.bendAvail_centralIdem heM.1
      have hM : ocut (Rb) h (rdW ((Ib).datum.smDualPiece hpI.1 ((Ib).datum.smPieceAt b (some j)))) =
          ocast (Rb) (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm
            (mateLetter (lawsb) (baseW ((Ib).datum.smPieceAt b (some j)))
              (rcut (lawsb) h (rdW ((Ib).datum.smPieceAt b (some j))))) := by
        erw [hq]
        exact RecordDatum.ocut_mate_cast' hb (hrdb _) hhc
      have hfix := (RecordDatum.ocut_eq_self_mate_iff (laws := lawsb) hsnake hb (obimod_rcut hhc (hrdb _)) hM
        hec).mp heq
      exact ⟨e, heM, (rcut_ocut (lawsb) hhc e _).symm.trans hfix⟩

end Bent

end SymPlGH.Paper.Section15
