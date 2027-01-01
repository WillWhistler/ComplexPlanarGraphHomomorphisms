module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellReaders
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePhys
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The readers and the physical realization of the vacua of the host of the cell (Lemma 15.16)

Lemma 15.16 (the projection rule), Section 13 and Lemmas 15.16, 15.17 and 15.19.

For the data of the host of the cell at a record frame (`CellBentData`), the two premises of the route on the vacua
of the host:

* the readers of the slot pieces pass the vacua when the projection rule holds on the words of wire letters for the
  maps realized at the bend frame (`CellBentData.readers`);
* the vacua are realized physically at the bend frame when the copies of the centre have their values at the unit
  realized with those of their adjoints (`CellBentData.physVacua`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Symmetric (sepMorW)
open ComplexRecordData (carriedFibre)

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Ib Notation.Wb Notation.rdW Notation.PFB Notation.Cfc
  Notation.srcD Notation.LObjY Notation.AlphY Notation.hW_eH_etc


variable {Y Np R' X E}

open scoped Notation.CuI Notation.WFPB

include Np in
include rd hδ in
/-- **The readers of the slot pieces pass the vacua of the host of the cell** (Lemma 15.16): the letters
are read on their words of wire letters by maps realized at the bend frame (`bendWire_realized_wireφ`), so the
readers pass the vacua when the projection rule holds on the words of wire letters for the maps realized there
(`FrobNewCodes.Placement.bendWire_readers`). -/
theorem CellBentData.readers (I : CellBentData Y Np R' X E) (hX : X.SupportRecord pair)
    (hw : (CuI).vacua.ProjRuleOn I.fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f)) :
    (CuI).vacua.Readers (rdW) :=
  Np.bendWire_readers R' Y.xfer Y.roots C Y.conj Y.keep X E rd hδ hX false I.hwire (Ib).laws I.laws I.fl
    (fun c => Np.bendWire_realized_wireφ R' Y.xfer Y.roots C Y.conj Y.keep X E rd hδ hX I.hwire I.hUL c) hw

include Np in
include rd hδ in
/-- **The host of the cell is realized physically at the bend frame** (Section 13 and
Lemmas 15.16, 15.17 and 15.19): its
maps are realized with their adjoints (`cellWireCell_physVacua`) when the copies of the centre have their values at
the unit realized with those of their adjoints; the cut of the empty word by the one incidence, the unit, is the
identity (`RecordDatum.phys0_ocut_unitIncZ`). -/
theorem CellBentData.physVacua (I : CellBentData Y Np R' X E)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair)
    (hc₀ : ∀ i, (WFPB).URealized R'.ι (lawsb) (I.c₀ i) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (I.c₀ i))) :
    (CuI).vacua.PhysVacua (PFB) :=
  cellWireCell_physVacua Y N R' X Np E rd hδ I.hK I.hO I.K I.Pp I.UL I.hN I.hper I.h₁ I.h₂ I.hUL I.hNe I.hNm I.hNu I.O
    I.A I.c₀ I.s₀ Unit (Rb).unitIncZ I.dB I.root (Rb).unitSlotInc ⊤ I.hcd I.hQs (RecordDatum.unitIncZ_central (lawsb))
    (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb))
    I.root_spec I.hstabm I.hstabc I.hstabs (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
    (RecordDatum.unitSlotInc_surj (R := Rb) ⊤) hav hX I.hUL hc₀
    (fun d => RecordDatum.phys0_ocut_unitIncZ
      (Np.bendWire_physFrameParts R' Y.xfer Y.roots C Y.conj Y.keep finite X E rd hδ hav hX false I.hwire).1 d)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
