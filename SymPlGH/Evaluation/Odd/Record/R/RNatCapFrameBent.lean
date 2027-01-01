module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFrameCorner
public import SymPlGH.Evaluation.Odd.Record.Cap.CapFrameAssembly
public import SymPlGH.Evaluation.Odd.Record.Cut.CutReadersReach
public import SymPlGH.Evaluation.Odd.Record.EntryBentNeutral
public import SymPlGH.Evaluation.Odd.Record.EntryBentDensities
public import SymPlGH.Evaluation.Odd.Record.EntryBentInstance
public import SymPlGH.Evaluation.Odd.Record.EntryBentFrame
public import SymPlGH.Evaluation.Odd.Record.R.RNatCapTestsAt
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireRootCut
public import SymPlGH.Evaluation.Odd.Record.VacuaCentralCut
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The data of the cap tests at every record frame from the cells

Lemmas 15.17, 15.19, 15.23 and 15.24.

At every record frame of the codes of the verification component with the readers of the action of `J`, at its
minimal available root and support record, take cell premises at the bend datum with the wire of the shore `false`
with positions and carriers at every corner and the projection rule on the words of wire letters for the maps
realized at the bend frame (`RNatBentCells`). Then:

* **the root passes the vacua of the cell** (Lemma 15.17; `RNatCell.BentCellPremises.availableCuts_root`): the cut of
  the empty word by the root is realized (`bendWire_realized_ocutRoot`), so is its map carried to the words of wire
  letters, and the projection rule at the empty word gives the equality of the two actions of the root on every vacuum
  (`RecordVacua.availableCuts_of_projRule`); so the root is a scalar of the whole lifts of the cell
  (`WireCell.lifts_scalar_of_available`);
* at every corner the positions and carriers give the corner data (`BentCornerData.ofParts`, with the densities
  `BentCornerParts.densities`), so the inputs of the route at the bend datum (`BentCellPremises.capRouteInputs`) have
  at each corner the charts of the corner;
* at the base data of every corner the tests of the cap tests hold (`BentCellPremises.capCornerTests`,
  `CapFrameTests.ofTable`): the charts carry the actual neutral diagrams, being the uncut charts cut by the corner
  (`carriesActual_of_cut`), a live slot reader below the corner reaches an atom since its cut does
  (`WholeLifts.reach_ne_none_of_cutReaders`), the bent trees are neutral (`BentCornerParts.neutral`), the pieces of the
  table sit at their slots (`slotOf_wirePieceAt`), and the readings of the stored blocks lie on finitely many rays
  (`EntryRouteInputs.rays_finite_capFrame`);
* so the data of the cap tests at every record frame follow (`rnatCapFrameInputsAt_of_cells`), the wire on the shore
  `false`.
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

variable {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders} (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb
  Notation.lawsb

include rd hδ in
/-- **The root passes the vacua of the cell** (Lemmas 15.16 and 15.17 at the empty word): at the minimal
available root and the support record of the frame, with the projection rule on the words of wire letters of the cell
for the maps realized at the bend frame, the cut of the empty word by the root is realized, so is its map carried to
the words of wire letters, and the projection rule at the empty word gives the equality of the two actions of the root
on every vacuum. -/
theorem BentCellPremises.availableCuts_root (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (B : BentCellPremises cell Np R' X E)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) :
    B.Cw.vacua.AvailableCuts (· = (Rb).root) :=
  RecordVacua.availableCuts_of_projRule B.Fl hw (lawsb).root_central (lawsb).root_idem
    (LinePlacement.realized_flatConj
      (Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false
        (Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false))
      R'.iso (fun h => local_adjoint C cell.conj cell.keep h) B.Fl B.hreal
      (by kernel_exact (Np.bendWire_realized_ocutRoot R' cell.xfer cell.roots C cell.conj cell.keep X E rd hav false)))

open scoped Notation.hsB_hbB

/-- **The inputs of the route at the bend datum from the positions and carriers** (Lemmas 15.17 and 15.24):
at every corner the corner data of its positions and carriers with their densities (`BentCornerData.ofParts`,
`BentCornerParts.densities`), the bent trees and caps of the cut charts being neutral by the projection rule. -/
def BentCellPremises.capRouteInputs (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) (hP : B.CornerParts)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) :
    EntryRouteInputs (Ib) hatoms :=
  ((⟨⟨0, Nat.two_pos⟩, B.Cw, B.hC, B.hslot, fun c₀ hc hζ => B.cornerPremises rd hδ hav hsupp hc
      (BentCornerData.ofParts (hP c₀ hc hζ).choose_spec.some
        ((hP c₀ hc hζ).choose_spec.some.densities rd hδ hav hsupp (hatoms := hatoms)
          ((hP c₀ hc hζ).choose_spec.some.neutral rd hδ hav hsupp hw)))⟩ :
    BentPremises cell Np R' X E hatoms).bentRouteInputs rd hδ hav hsupp).entryRouteInputs rd hδ hav hsupp

set_option maxHeartbeats 1200000 in
include rd hδ in
/-- **The tests of the cap tests at every corner of the inputs of the route at the bend datum**
(Section 15): at the base data of a corner (`EntryRouteInputs.capFrameBase`), the tests of
`CapFrameTests.ofTable` with the identity numbering of the fitted blocks: the cut charts are the uncut charts, over
which the whole lifts are actual, cut by the corner (`carriesActual_of_cut`); a live slot reader below the corner
reaches an atom since its cut does (`WholeLifts.reach_ne_none_of_cutReaders`); the bent trees of the cut charts are
neutral (`BentCornerParts.neutral`); the first fitting block; the pieces of the table at their slots
(`slotOf_wirePieceAt`); the zero projections and passages of the letters of the pieces; and the readings of the stored
blocks on finitely many rays (`EntryRouteInputs.rays_finite_capFrame`). -/
theorem BentCellPremises.capCornerTests (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) (hP : B.CornerParts)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) :
    (B.capRouteInputs rd hδ hav hsupp (hatoms := hatoms) hP hw).CapCornerTests (hsB) (hbB) := by
  intro c₀ hc hζ heS par ρT hρT T ha
  have hF := (hP c₀ hc hζ).choose_spec.some.charts_facts rd hδ hav hsupp
  have hch := B.obimod_slotCharts rd hδ hav hsupp hc (hP c₀ hc hζ).choose
  have hW := WireCell.lifts_laws B.hC
  have hcs : (Rb).star c₀ = c₀ := hc.2.1
  have hcc : (Rb).prod c₀ c₀ = c₀ := hc.2.2.1
  have hls : ∀ a, (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).base a ∈ Set.range wemb ∧
      (Rb).dual ((wireTableShared (Ib) (Wb) (hWb) hW par hρT T).base a) ∈ Set.range wemb := fun a =>
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hA := WholeLifts.carriesActual_of_cut (hc := hc.1.1) (hcc := hcc) (hcs := hcs) (hls := hls)
    (hrdb := (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader)
    (hrdadj := (wireTableShared (Ib) (Wb) (hWb) hW par hρT T).oadj_reader) hc.1.2 hF.2.2.2.1 hch hF.2.2.2.2
  have hreachV := WholeLifts.reach_ne_none_of_cutReaders hc.1.2 hcs hcc
    (fun a => ocut_eq_rcut_of_letterCentralOn hc.1.1 (fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨_, rfl⟩)
      _ ((wireTableShared (Ib) (Wb) (hWb) hW par hρT T).obimod_reader a)) hF.2.2.1
  have hp : (Rb).PivotalBends' := adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs
      (Eb).readerL)
    (X.fusedBendWire_capsSys (Eb).srt (Eb).rs (Eb).readerL false).1 (X.fusedBendWire_capsSys (Eb).srt (Eb).rs
        (Eb).readerL false).2
  have b₀ : Fin T.fitCount := Fin.natAdd T.count ⟨0, Fintype.card_pos_iff.mpr ⟨⟨0, Fin.elim0⟩⟩⟩
  exact ⟨CapFrameTests.ofTable _ (hsB) (hbB) hp hρT T hA (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) hreachV
    ((hP c₀ hc hζ).choose_spec.some.neutral rd hδ hav hsupp hw).1 b₀ (slotOf_wirePieceAt (Wb) (lawsb) _ _ par _ _ _ _)
    (fun _ => 0) (fun _ _ => 0)
    ((B.capRouteInputs rd hδ hav hsupp (hatoms := hatoms) hP hw).rays_finite_capFrame hc hζ par hρT T)⟩

end RNatCell

end Bent

set_option maxHeartbeats 900000 in
/-- **The data of the cap tests at every record frame from the cells** (Section 15): at every record
frame the cell premises of `RNatBentCells` give the inputs of the route at the bend
datum (`BentCellPremises.capRouteInputs`); the root passes the vacua of the cell (`BentCellPremises.availableCuts_root`)
and is a scalar of its whole lifts; with the tests at the corners (`BentCellPremises.capCornerTests`) the data of the
cap tests follow at the wire of the shore `false`. -/
theorem rnatCapFrameInputsAt_of_cells (h : RNatBentCells) : RNatCapFrameInputsAt := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, hP, hw⟩ := h C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL
    hF.opening hF.resolution hF.centre hF.available hF.support
  refine ⟨false, ?_⟩
  exact (B.capRouteInputs rd hδ hF.available hF.support (hatoms := hF.atoms) hP hw).nonempty_capFrameInputs
    (X.fusedBend_snakeSys E.srt E.rs E.readerL)
    (X.fusedBend_standardBendsSys E.srt E.rs E.readerL) hF.rootScalar
    (WireCell.lifts_scalar_of_available B.hC (B.availableCuts_root rd hδ hF.available hF.support hw) rfl
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws.root_central)
    (B.capCornerTests rd hδ hF.available hF.support hP hw)

end SymPlGH.Evaluation.Odd.Record
