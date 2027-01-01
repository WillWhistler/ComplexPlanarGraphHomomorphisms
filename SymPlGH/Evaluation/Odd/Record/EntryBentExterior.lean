module

public import SymPlGH.Evaluation.Odd.Record.EntryBentPremises
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireExterior
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The corner premises from the exterior actions of the bend datum

Lemmas 13.28, 15.16 and 15.17, Section 15.

At a corner `c₀` of the bend datum with the wire, the exterior actions are the turned pair actions of the host of the
cell on the pieces (`FrobNewCodes.Placement.bentExterior`): the type of a piece is the given one when it is live at
`c₀` and a common type `t` with `c₀` below its incidence when it is dead. They are realized physically with their
adjoints (`ophys_bentExterior_lact`, `ophys_bentExterior_ract`), the right action lands in the reader
(`bentExterior_ract_reader`), and `c₀` lies below the incidences of their types (`prod_inc_bentExterior`). With the cut
laws of these actions (`bentExterior_cut_laws`) and the remaining premises they give the premises of the corner inputs
(`RNatCell.BentCornerPremises.ofBentExterior`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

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
  (E : X.ExtendedReaders)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_qB_etc Notation.Rb Notation.lawsb Notation.rdS
  Notation.wW Notation.dW Notation.HW

set_option hygiene false in
local notation "EX" => FrobNewCodes.Placement.bentExterior R' X E Fl hH bp ξ rdM hfl c₀ tyN t

set_option maxHeartbeats 960000

include rd hδ in
/-- **The premises of the corner inputs from the turned pair actions of the host** (Lemmas 13.28, 15.16 and 15.17,
Section 15): at the minimal available root and the support record of the frame, a family of pieces with its laws and
mates, vacua of the cell with their laws passing its readers, `c₀` passing the projection of every vacuum, the vacua
realized physically; fused letters of the cell with a host of four wire pairs and actions of its blocks, the fused
pair words of the letters of the pieces, types of the live pieces with `c₀` below their incidences and a type `t` with
`c₀` below its incidence, the cut laws of the turned pair actions; the caps of the wire letters, the passages of the
blocks, the readings of the letters on their wire words, the cups and the readers of the family realized physically;
the Grams of the cut readers, a bound and the block densities. -/
def BentCornerPremises.ofBentExterior {Cw : WireCell (lawsb)} (hC : Cw.Laws)
    {hmin : ∀ a, (Rb).IsAtomIdem a → (Rb).MinimalCentral a ∧ (Rb).star a = a} {c₀ : (Rb).Reg → (Ib).L.K}
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    {p' : ℕ}
    {baseM : Fin p' → Fin (Rb).letters}
    (rdM : (Rb).PieceReaders baseM)
    (hrdb : ∀ a, (Rb).OBimod (lawsb) (rdM a))
    (hri : ∀ a, ocomp (lawsb) (rdM a) (rdM a) = rdM a)
    (hra : ∀ a, oadj (lawsb) (rdM a) = rdM a)
    (hls : ∀ a, baseM a ∈ Set.range wemb)
    (ι : Fin (Ib).datum.slotPieces → Fin p')
    (hbase : (fun a => baseM (ι a)) = wemb ∘ (Ib).datum.slotPieceBase)
    (hrdι : HEq (fun a => rdM (ι a)) (rdS))
    (hmate : ∀ k : (WireCell.lifts Cw).Atom, (Rb).prod k.1 c₀ = k.1 → ∀ a, ∃ (a' : Fin p')
      (hb : baseM a' = (Rb).dual (baseM a)),
      ocut (Rb) k.1 (cutReaders (Rb) c₀ rdM a') = ocut (Rb) k.1 (ocast (Rb) (congrArg (fun x => [x]) hb).symm
      (congrArg (fun x => [x]) hb).symm (mateLetter (lawsb) (baseM a) (cutReaders (Rb) c₀ rdM a))))
    (Y : Cw.vacua.Vacua) (hY : Y.Laws) (hrdV : Cw.vacua.Readers rdM)
    (hcV : ∀ v, ocut (Rb) c₀ (Cw.vacua.e v) = rcut (lawsb) c₀ (Cw.vacua.e v))
    (hPV : Cw.vacua.PhysVacua (PFB))
    (Fl : Cw.vacua.FusedLetters) (hH : Cw.host = HW) (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hξ : ξ ≠ 0)
    (hfl : ∀ a, Fl.fl (baseM a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseM a) = [dW, (Rb).dual dW])
    (tyN : Fin p' → Cw.vacua.WT) (t : Cw.vacua.WT)
    (hlive : ∀ a, ocut (Rb) c₀ (rdM a) ≠ 0 → (Rb).prod c₀ (Cw.vacua.wholeLifts.inc (tyN a)) = c₀)
    (ht : (Rb).prod c₀ (Cw.vacua.wholeLifts.inc t) = c₀)
    (hE : ((EX).cut c₀).Laws)
    (hcap : OPhys (lawsb) (PFB) (ocap (lawsb) wW)) (hcap' : OPhys (lawsb) (PFB) (ocap (lawsb) ((Rb).dual wW)))
    (hFφ : ∀ c, OPhys (lawsb) (PFB) (Fl.φ c)) (hbp_p : bp.Phys (PFB))
    (hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseM a))) (hrd : ∀ a, OPhys (lawsb) (PFB) (rdM a))
    {pa : Fin p' → (Rb).Reg → (Ib).L.K}
    {qa : Fin p' → (Rb).Reg → (Ib).L.K}
    (hpc : ∀ a, (Rb).IsCentral (pa a))
    (hpp : ∀ a, (Rb).prod (pa a) (pa a) = pa a)
    (hqq : ∀ a, (Rb).prod (qa a) (qa a) = qa a)
    (hpb : ∀ a, (Rb).prod c₀ (pa a) = pa a)
    (hp : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (pieceCup (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a)) = (Cw.vacua.b ((EX).ty a).1 : (Ib).L.K) • pa a)
    (hq : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (oadj (lawsb) (pieceCap (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a))) =
      (Cw.vacua.b ((EX).ty a).1 : (Ib).L.K) • qa a)
    (bound : ℕ)
    (hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
      (ρT : ∀ e : (WireCell.lifts Cw).Atom, (WireCell.lifts Cw).AtomReading
      (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts).ty
      ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts).ty) par e)
      (hρT : ∀ e : (WireCell.lifts Cw).Atom, (Rb).prod e.1 c₀ = e.1 → (ρT e).Laws)
      (T : (WireCell.lifts Cw).StoredTable (CLB)
      (LegGens.sup (WholeLifts.LiftGen Cw.vacua.wholeLifts (EX).toLocalActions.charts (qB)) (Cw.vacua.VacGen (qB)))
      (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts)
      ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts).ty) (fun _ => par) ρT
      bound
      fun e => (Rb).prod e.1 c₀ = e.1)
      (e : (WireCell.lifts Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1),
      AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws hC) par hρT T)
      (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts) c₀
      (WireCell.lifts_laws hC) ((WireCell.lifts Cw).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he
      (ρT e) (hρT e he) (T.genDataAt e) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock e)) :
    BentCornerPremises cell Np R' X E Cw hC hmin c₀ :=
  have Cl := (Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
    false
    (Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false)).1
  ⟨p', baseM, rdM, hrdb, hri, hra, hls, ι, hbase, hrdι, hmate, Y, hY, hrdV, hcV, hPV, (EX),
    fun a => FrobNewCodes.Placement.ophys_bentExterior_lact cell.xfer cell.roots C cell.conj cell.keep Cl hPV hcap
      hcap' hrd hFφ hbp_p hξ a,
    fun a => FrobNewCodes.Placement.ophys_bentExterior_ract cell.xfer cell.roots C cell.conj cell.keep Cl hPV hcap
      hcap' hrd hFφ hbp_p hξ a,
    FrobNewCodes.Placement.bentExterior_ract_reader hri, hE,
    FrobNewCodes.Placement.prod_inc_bentExterior hlive ht, hcup, hrd, pa, qa, hpc, hpp, hqq, hpb, hp, hq, bound, hden⟩

include rd hδ in
/-- **The premises of the corner inputs at a member from the turned pair actions of the host**
(Section 15, Theorem 15.1,
Lemmas 15.16, 15.17 and 17.24): as `BentCornerPremises.ofBentExterior`, at a central self-adjoint idempotent
`c₀` (a member or class corner below a corner) whose cut readers pass the vacua, with the types of the live pieces at
`c₀`, the cut laws of the turned pair actions, the physical realizations, the Grams of the cut readers, a bound and
the block densities. -/
def BentCornerPremisesAt.ofBentExterior {Cw : WireCell (lawsb)} (hC : Cw.Laws)
    {hmin : ∀ a, (Rb).IsAtomIdem a → (Rb).MinimalCentral a ∧ (Rb).star a = a} {c₀ : (Rb).Reg → (Ib).L.K}
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hcC : (Rb).IsCentral c₀) (hcs : (Rb).star c₀ = c₀) (hcc : (Rb).prod c₀ c₀ = c₀)
    {p' : ℕ}
    {baseM : Fin p' → Fin (Rb).letters}
    (rdM : (Rb).PieceReaders baseM)
    (hrdb : ∀ a, (Rb).OBimod (lawsb) (rdM a))
    (hri : ∀ a, ocomp (lawsb) (rdM a) (rdM a) = rdM a)
    (hra : ∀ a, oadj (lawsb) (rdM a) = rdM a)
    (ι : Fin (Ib).datum.slotPieces → Fin p')
    (hbase : (fun a => baseM (ι a)) = wemb ∘ (Ib).datum.slotPieceBase)
    (hrdι : HEq (fun a => rdM (ι a)) (rdS))
    (Y : Cw.vacua.Vacua) (hY : Y.Laws) (hrdc : Cw.vacua.Readers (fun a => ocut (Rb) c₀ (rdM a)))
    (hPV : Cw.vacua.PhysVacua (PFB))
    (Fl : Cw.vacua.FusedLetters) (hH : Cw.host = HW) (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hξ : ξ ≠ 0)
    (hfl : ∀ a, Fl.fl (baseM a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseM a) = [dW, (Rb).dual dW])
    (tyN : Fin p' → Cw.vacua.WT) (t : Cw.vacua.WT)
    (hlive : ∀ a, ocut (Rb) c₀ (rdM a) ≠ 0 → (Rb).prod c₀ (Cw.vacua.wholeLifts.inc (tyN a)) = c₀)
    (ht : (Rb).prod c₀ (Cw.vacua.wholeLifts.inc t) = c₀)
    (hE : ((EX).cut c₀).Laws)
    (hcap : OPhys (lawsb) (PFB) (ocap (lawsb) wW)) (hcap' : OPhys (lawsb) (PFB) (ocap (lawsb) ((Rb).dual wW)))
    (hFφ : ∀ c, OPhys (lawsb) (PFB) (Fl.φ c)) (hbp_p : bp.Phys (PFB))
    (hcup : ∀ a, OPhys (lawsb) (PFB) (ocup (lawsb) (baseM a))) (hrd : ∀ a, OPhys (lawsb) (PFB) (rdM a))
    {pa : Fin p' → (Rb).Reg → (Ib).L.K}
    {qa : Fin p' → (Rb).Reg → (Ib).L.K}
    (hpc : ∀ a, (Rb).IsCentral (pa a))
    (hpp : ∀ a, (Rb).prod (pa a) (pa a) = pa a)
    (hqq : ∀ a, (Rb).prod (qa a) (qa a) = qa a)
    (hpb : ∀ a, (Rb).prod c₀ (pa a) = pa a)
    (hp : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (pieceCup (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a)) = (Cw.vacua.b ((EX).ty a).1 : (Ib).L.K) • pa a)
    (hq : ∀ a, (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb))
      (oadj (lawsb) (pieceCap (lawsb) (fun a => ocut (Rb) c₀ (rdM a)) a))) =
      (Cw.vacua.b ((EX).ty a).1 : (Ib).L.K) • qa a)
    (bound : ℕ)
    (hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
      (ρT : ∀ e : (WireCell.lifts Cw).Atom, (WireCell.lifts Cw).AtomReading
      (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts).ty
      ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts).ty) par e)
      (hρT : ∀ e : (WireCell.lifts Cw).Atom, (Rb).prod e.1 c₀ = e.1 → (ρT e).Laws)
      (T : (WireCell.lifts Cw).StoredTable (CLB)
      (LegGens.sup (WholeLifts.LiftGen Cw.vacua.wholeLifts (EX).toLocalActions.charts (qB)) (Cw.vacua.VacGen (qB)))
      (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts)
      ((WireCell.lifts Cw).dim ∘ (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts).ty) (fun _ => par) ρT
      bound
      fun e => (Rb).prod e.1 c₀ = e.1)
      (e : (WireCell.lifts Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1),
      AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws hC) par hρT T)
      (slotCharts Np R' X E ι hbase hrdι c₀ ((EX).cut c₀).charts) c₀
      (WireCell.lifts_laws hC) ((WireCell.lifts Cw).split (WireCell.lifts_laws hC) fun a h => (hmin a h).1) e he
      (ρT e) (hρT e he) (T.genDataAt e) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock e)) :
    BentCornerPremisesAt cell Np R' X E Cw hC hmin c₀ :=
  have Cl := (Np.bendAdjoin_physFrameParts R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
    false
    (Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false)).1
  ⟨hcC, hcs, hcc, p', baseM, rdM, hrdb, hri, hra, ι, hbase, hrdι, Y, hY, hrdc, hPV, (EX),
    fun a => FrobNewCodes.Placement.ophys_bentExterior_lact cell.xfer cell.roots C cell.conj cell.keep Cl hPV hcap
      hcap' hrd hFφ hbp_p hξ a,
    fun a => FrobNewCodes.Placement.ophys_bentExterior_ract cell.xfer cell.roots C cell.conj cell.keep Cl hPV hcap
      hcap' hrd hFφ hbp_p hξ a,
    FrobNewCodes.Placement.bentExterior_ract_reader hri, hE,
    FrobNewCodes.Placement.prod_inc_bentExterior hlive ht, hcup, hrd, pa, qa, hpc, hpp, hqq, hpb, hp, hq, bound,
    hden⟩

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
