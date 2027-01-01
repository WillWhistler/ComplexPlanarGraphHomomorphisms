module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapFrameCornerClass
public import SymPlGH.Evaluation.Odd.Record.R.RNatCapFrameBent
public import SymPlGH.Evaluation.Odd.Record.EntryBentNeutral
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The data of the cap tests at the class corners of every record frame from the cells

Lemmas 15.19, 15.23 and 15.24 (the type is fixed along live transport while the support moves per
reader), Lemmas 15.17 and 17.24.

At every record frame, take cell premises at the bend datum with the wire of the shore `false` with a relation of
class corners below the corners: the member laws, the class corners passing the vacua, the readers and their mates,
whole-lift scalars with the atoms below each closed under the paths of its cut readers, covering the atoms below the
corner and pairwise orthogonal, with positions and carriers at the class corners and the projection rule on the words
of wire letters (`RNatBentCellsMem`). Then:

* the inputs of the route at the class corners follow (`BentCellPremises.capClassInputs`), the block densities at the
  class corners coming from the neutral bent trees and caps (`BentCellPremises.cornerDensitiesMem_of`);
* at the base data of every class corner the tests of the cap tests hold (`BentCellPremises.capClassCornerTests`,
  `CapFrameTestsPass.ofTable`): the charts carry the actual neutral diagrams, being the uncut charts cut by the class
  corner, which passes the slot readers (`carriesActual_of_cutPass`, the middle cut fixing the lawful cut charts by
  `middleCut_chart_of_reader`); a live slot reader below the class corner reaches an atom since its cut does
  (`WholeLifts.reach_ne_none_of_cutReaders`); the bent trees are neutral (`BentCornerPartsMem.neutral`); the pieces of
  the table sit at their slots (`slotOf_wirePieceAt`); and the readings of the stored blocks lie on finitely many rays
  (`StoredTable.rays_finite_genDataAt`);
* the root passes the vacua of the cell, so it is a scalar of the whole lifts (`BentCellPremises.availableCuts_root`),
  and the data of the cap tests at the class corners at every record frame follow
  (`rnatCapClassFramesAt_of_cellsMem`, through `EntryRouteClassInputs.nonempty_capClassFrameInputs`).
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
  Notation.lawsb Notation.rdW Notation.hsB_hbB

include rd hδ in
/-- **The inputs of the route at the class corners from the cell premises** (Lemmas 15.17, 15.19 and 15.24): the
premises at the class corners (`BentCellPremises.bentPremisesMem`) with the block densities from the neutral bent trees
and caps of the cut charts (`BentCellPremises.cornerDensitiesMem_of`), at the minimal available root and the support
record of the frame. -/
def BentCellPremises.capClassInputs (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb)
    (hcr : B.ClassReaders Mb) (hcl : B.ClassClosed Mb) (hcov : B.MemberCover Mb) (hcovr : B.MemberCoverRoot Mb)
    (hor : B.ClassOrth Mb)
    (hS : B.ClassScalar Mb) (hP : B.CornerPartsMem Mb)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) :
    EntryRouteClassInputs (Ib) hatoms :=
  ((B.bentPremisesMem rd hδ hav hsupp hMb hV hT hcr hcl hcov hcovr hor hS hP
    (B.cornerDensitiesMem_of rd hδ hav hsupp hatoms hMb hV hT hcr hcl hS hw)).bentRouteInputsMem rd hδ hav
      hsupp).entryRouteClassInputs rd hδ hav hsupp

set_option maxHeartbeats 1400000 in
include rd hδ in
/-- **The tests of the cap tests at every class corner of the inputs of the route at the bend datum**
(Section 15): at the base data of a class corner (`capFrameBasePassAt`), the tests of
`CapFrameTestsPass.ofTable` with the identity numbering of the fitted blocks: the cut charts are the uncut charts, over
which the whole lifts are actual, cut by the class corner, which passes the slot readers (`carriesActual_of_cutPass`,
the middle cut fixing the lawful cut charts by `middleCut_chart_of_reader`); a live slot reader below the class corner
reaches an atom since its cut does (`WholeLifts.reach_ne_none_of_cutReaders`); the bent trees of the cut charts are
neutral (`BentCornerPartsMem.neutral`); the first fitting block; the pieces of the table at their slots
(`slotOf_wirePieceAt`); the zero projections and passages; and the readings of the stored blocks on finitely many rays
(`StoredTable.rays_finite_genDataAt`). -/
theorem BentCellPremises.capClassCornerTests (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) {Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop}
    (hMb : MemberLaws R' X E Mb) (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb)
    (hcr : B.ClassReaders Mb) (hcl : B.ClassClosed Mb) (hcov : B.MemberCover Mb) (hcovr : B.MemberCoverRoot Mb)
    (hor : B.ClassOrth Mb)
    (hS : B.ClassScalar Mb) (hP : B.CornerPartsMem Mb)
    (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) :
    (B.capClassInputs rd hδ hav hsupp (hatoms := hatoms) hMb hV hT hcr hcl hcov hcovr hor hS hP hw).CapClassCornerTests
      (hsB) (hbB) := by
  intro c₀ hc hζ c h par ρT hρT T ha
  have hF := (hP c₀ hc hζ).choose_spec.some.charts_facts rd hδ hav hsupp hMb hV h (hT c₀ c h)
  have hch := B.obimod_slotChartsAt rd hδ hav hsupp hc c ((hP c₀ hc hζ).choose c h)
  have hW := WireCell.lifts_laws B.hC
  have hcC : (Rb).IsCentral c := hMb.central c₀ c h
  have hcs : (Rb).star c = c := MemberLaws.star R' X E hMb h
  have hcc : (Rb).prod c c = c := hMb.idem c₀ c h
  have hsnake : (Rb).Snake := adjoinWire_snake (hsB) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (wireSlotReader (Wb) (lawsb) a) := fun a =>
    RecordDatum.obimod_readerOfSlot (lawsb) _
  have hrdadj : ∀ a, oadj (lawsb) (wireSlotReader (Wb) (lawsb) a) = wireSlotReader (Wb) (lawsb) a := fun a =>
    RecordDatum.oadj_readerOfSlot (lawsb) _
  have hrdi : ∀ a, ocomp (lawsb) (wireSlotReader (Wb) (lawsb) a) (wireSlotReader (Wb) (lawsb) a) =
      wireSlotReader (Wb) (lawsb) a := fun a => RecordDatum.readerOfSlot_idem (lawsb) _
  have hrb : ∀ a, (Rb).OBimod (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) c a) := obimod_cutReaders hcC hrdb
  have hri : ∀ a, ocomp (lawsb) (wireCornerReaders (Ib) (Wb) (hWb) c a) (wireCornerReaders (Ib) (Wb) (hWb) c a) =
      wireCornerReaders (Ib) (Wb) (hWb) c a := cutReaders_idem hcC hcc hrdb hrdi
  have hM := fun a => middleCut_chart_of_reader hcC (hcr c₀ c h) hcc hrdb a
    (by have h' := reader_chart hF.1 hrb hsnake hri a; rw [hF.2.2.2.2] at h'; exact h')
  have hA := carriesActual_of_cutPass (hc := hcC) (hcR := hcr c₀ c h) (hcc := hcc) (hcs := hcs) (hrdb := hrdb)
    (hrdadj := hrdadj) (hS c₀ c h).1 hF.2.2.2.1 hch hM hF.2.2.2.2
  have hneu := ((hP c₀ hc hζ).choose_spec.some.neutral rd hδ hav hsupp hMb hV h (hT c₀ c h) (hcr c₀ c h)
    (hS c₀ c h).1 hw).1
  have hreachV := WholeLifts.reach_ne_none_of_cutReaders (hS c₀ c h).1 hcs hcc (hcr c₀ c h) hF.2.2.1
  have hp : (Rb).PivotalBends' := adjoinWire_pivotalBends' _ (X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs
      (Eb).readerL)
    (X.fusedBendWire_capsSys (Eb).srt (Eb).rs (Eb).readerL false).1 (X.fusedBendWire_capsSys (Eb).srt (Eb).rs
        (Eb).readerL false).2
  have b₀ : Fin T.fitCount := Fin.natAdd T.count ⟨0, Fintype.card_pos_iff.mpr ⟨⟨0, Fin.elim0⟩⟩⟩
  let K := (B.capClassInputs rd hδ hav hsupp (hatoms := hatoms) hMb hV hT hcr hcl hcov hcovr hor hS hP hw).corner c₀
    hc hζ c h
  have hfin := T.rays_finite_genDataAt (S := wireTableShared (Ib) (Wb) (hWb) hW par hρT T) K.hcl K.top K.finite K.hX
    K.hA hW hρT
  exact ⟨CapFrameTestsPass.ofTable _ (hsB) (hbB) hp hρT T hA (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) hreachV
    hneu b₀ (slotOf_wirePieceAt (Wb) (lawsb) _ _ par _ _ _ _) (fun _ => 0) (fun _ _ => 0) hfin⟩

end RNatCell

end Bent

set_option maxHeartbeats 1000000 in
/-- **The data of the cap tests at the class corners of every record frame from the cells**
(Lemmas 15.17, 15.19, 15.23 and 15.24): at every record frame the cell premises of
`RNatBentCellsMem` give the inputs of the route at the class
corners (`BentCellPremises.capClassInputs`); the root passes the vacua of the cell
(`BentCellPremises.availableCuts_root`) and is a scalar of its whole lifts; with the tests at the class corners
(`BentCellPremises.capClassCornerTests`) the data of the cap tests at the class corners follow
(`EntryRouteClassInputs.nonempty_capClassFrameInputs`), the wire on the shore `false`. -/
theorem rnatCapClassFramesAt_of_cellsMem (h : RNatBentCellsMem) : RNatCapClassFramesAt := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  obtain ⟨rd, hδ⟩ := hF.readers
  obtain ⟨B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, -⟩ :=
    h C hs finite roots pair S cell N Np hN R' X E rd hδ hF.ownReaders hF.ranked hF.chain_overL hF.opening
      hF.resolution hF.centre hF.available hF.support
  refine ⟨false, ?_⟩
  exact (B.capClassInputs rd hδ hF.available hF.support (hatoms := hF.atoms) hMb hV hT hcr hcl hcov hcovr hor hS hP
      hw).nonempty_capClassFrameInputs (X.fusedBend_snakeSys E.srt E.rs E.readerL)
    (X.fusedBend_standardBendsSys E.srt E.rs E.readerL) hF.rootScalar
    (WireCell.lifts_scalar_of_available B.hC (B.availableCuts_root rd hδ hF.available hF.support hw) rfl
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws.root_central)
    (B.capClassCornerTests rd hδ hF.available hF.support hMb hV hT hcr hcl hcov hcovr hor hS hP hw)

end SymPlGH.Evaluation.Odd.Record
