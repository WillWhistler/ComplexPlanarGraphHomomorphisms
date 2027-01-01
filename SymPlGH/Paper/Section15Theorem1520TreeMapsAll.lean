module

public import SymPlGH.Paper.Section15Theorem1520PrintedAll
public import SymPlGH.Paper.Section15Theorem1520TreeMapsProgram
public import SymPlGH.Paper.Section15Theorem1520ClustersProducer
public import SymPlGH.Paper.Section15Theorem1520FrameDataAt
public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralFinal

/-!
# Theorem 15.20 as printed, for every tree map

Theorem 15.20 at the tests of the cuts of the cell (`theorem_15_20_printed_all_of_treeMaps`): the form of one entry
at every printed cut under `h`, with one list and one program for all cuts, for the tree maps of state coupons and the
maps `c(z)`, and for every tree map whose nodes are realisable maps of bounded size
(`EntryRouteClassInputs.FormAtEveryPrintedTreeMapOneProgram`), from the form of one entry at every atom for these tree
maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section15Steps

set_option hygiene false in
local notation "NC" => openedNewCodes (cellCodes cell Lc) L

set_option hygiene false in
local notation "NpC" => cellPlacement cell (cellCodes cell Lc) L

set_option maxHeartbeats 3000000 in
/-- **The form of one entry for every tree map at every atom of the inputs at a record frame** (Theorem 15.20), from
the printers of the tree maps at the class corners: the laws of a tree state at every class corner of the inputs at
the record frame (`frameClassInputs_cornerTreeLaws`) give the form of one entry
(`EntryRouteClassInputs.formAtEveryPrintedTreeMap_of_laws`). -/
theorem frame_formAtEveryPrintedTreeMap {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (hLc : cell.OwnCodesJ Lc)
    (hN : RNatCodes cell (NpC))
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF)
    (Pin : ∀ (W : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.WireLetters), W.Laws → ∀ N,
      PrintInterface (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum N)
    (hPr : ∀ (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
      (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
      (B : RNatCell.BentCellPremises cell (NpC) R' X E) {Mb : _ → _ → Prop} (hMb : RNatCell.MemberLaws R' X E Mb)
      (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb) (hcr : B.ClassReaders Mb) (hcl : B.ClassClosed Mb)
      (hcov : B.MemberCover Mb) (hcovr : B.MemberCoverRoot Mb) (hor : B.ClassOrth Mb) (hS : B.ClassScalar Mb)
      (hP : B.CornerPartsMem Mb)
      (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f =>
        ((NpC).bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι
          (adjoinWire_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
            (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
              (X.fusedWire_lawsSys E.srt E.rs E.readerL false))) f)),
      let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor
        hS hP hw
      ∀ (c₀ : ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.adjoinWire A.W).Reg →
        (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).L.K),
      ∀ (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
      (hζ : ∑ i, ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.adjoinWire A.W).reading i * c₀ i = 1),
      ∀ N (dict : (Pin A.W A.hW N).Dict), (Pin A.W A.hW N).Covers dict →
        EntryRouteClassInputs.TreePrintersAt A c₀ hc₀ hζ N (Pin A.W A.hW N) dict) :
    ∀ (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
      (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
      (B : RNatCell.BentCellPremises cell (NpC) R' X E) {Mb : _ → _ → Prop} (hMb : RNatCell.MemberLaws R' X E Mb)
      (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb) (hcr : B.ClassReaders Mb) (hcl : B.ClassClosed Mb)
      (hcov : B.MemberCover Mb) (hcovr : B.MemberCoverRoot Mb) (hor : B.ClassOrth Mb) (hS : B.ClassScalar Mb)
      (hP : B.CornerPartsMem Mb)
      (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f =>
        ((NpC).bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι
          (adjoinWire_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
            (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
              (X.fusedWire_lawsSys E.srt E.rs E.readerL false))) f)),
      let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor
        hS hP hw
      ∀ (c₀ : ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.adjoinWire A.W).Reg →
        (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).L.K),
      ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.adjoinWire A.W).reading i * c₀ i = 1 →
      ∀ N, EntryRouteClassInputs.FormAtEveryPrintedTreeMap A c₀ N (Pin A.W A.hW N) := by
  intro rd hδ B Mb hMb hV hT hcr hcl hcov hcovr hor hS hP hw A c₀ hc₀ hζ N
  exact EntryRouteClassInputs.formAtEveryPrintedTreeMap_of_laws _ hc₀ hζ hF.rootScalar N (Pin A.W A.hW N)
    (fun c hcls par ρT hρT T => frameClassInputs_cornerTreeLaws rd hδ hF.available hF.support hF.atoms B hMb hV hT
      hcr hcl hcov hcovr hor hS hP hw c₀ hc₀ hζ c hcls par ρT hρT T)
    (hPr rd hδ B hMb hV hT hcr hcl hcov hcovr hor hS hP hw c₀ hc₀ hζ N)

set_option maxHeartbeats 3000000 in
/-- **Theorem 15.20 as printed at the tests of the cuts of the cell, for every tree map**: `theorem_15_20_flatTrees`
with, at every atom `c₀`, Theorem 15.20 for every tree map of realisable nodes of bounded size with one program for
all cuts, from the form of one entry for these tree maps at every atom and every bound. -/
theorem theorem_15_20_printed_all_of_treeMaps {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (hLc : cell.OwnCodesJ Lc)
    (hN : RNatCodes cell (NpC))
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF)
    (Pin : ∀ (W : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.WireLetters), W.Laws → ∀ N,
      PrintInterface (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum N)
    (hTM : ∀ (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
      (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
      (B : RNatCell.BentCellPremises cell (NpC) R' X E) {Mb : _ → _ → Prop} (hMb : RNatCell.MemberLaws R' X E Mb)
      (hV : B.MemberVacua Mb) (hT : B.ClassMates Mb) (hcr : B.ClassReaders Mb) (hcl : B.ClassClosed Mb)
      (hcov : B.MemberCover Mb) (hcovr : B.MemberCoverRoot Mb) (hor : B.ClassOrth Mb) (hS : B.ClassScalar Mb)
      (hP : B.CornerPartsMem Mb)
      (hw : B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f =>
        ((NpC).bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι
          (adjoinWire_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
            (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
              (X.fusedWire_lawsSys E.srt E.rs E.readerL false))) f)),
      let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor
        hS hP hw
      ∀ (c₀ : ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.adjoinWire A.W).Reg →
        (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).L.K),
      ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, ((X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.adjoinWire A.W).reading i * c₀ i = 1 →
      ∀ N, EntryRouteClassInputs.FormAtEveryPrintedTreeMap A c₀ N (Pin A.W A.hW N)) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ (rd : _) (hδ : _) (B : RNatCell.BentCellPremises cell (NpC) R' X E) (Mb : _) (hMb : _) (hV : _) (hT : _)
      (hcr : _) (hcl : _) (hcov : _) (hcovr : _) (hor : _) (hS : _) (hP : _) (hw : _),
      RNatCell.HostCellForm cell (NC) (NpC) R' X E (by kernel_exact B.Cw) ∧
    let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor hS
      hP hw
    (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
    ∃ (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
      (hO : MatOverL X.L cell.O.res.ι) (T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)),
      HEq T (cell.twoLetterTestsN (cellCodes cell Lc) L R' X E hK hO (cell.testNaturals_ownCodes hLc L R' X E)
        (RNatCell.bentCellOrbit cell (NC) R' X E)) ∧
      T.SlotStable ∧ TestScalar (WireCell.lifts A.C) T (I.datum.adjoinWire A.W).root ∧
      ∀ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 →
        EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram A c₀ ∧
          EntryRouteClassInputs.FormAtEveryPrintedTreeMapOneProgram A c₀ (Pin A.W A.hW) ∧ TestScalar (WireCell.lifts A.C) T c₀ ∧
          ∀ e : (I.datum.adjoinWire A.W).Reg → I.L.K, IsPrintedCut (WireCell.lifts A.C) T e →
            PulledBackUnder (W := WireCell.lifts A.C) T c₀ e := by
  intro I
  obtain ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw, hex, hK, hO, T, hTe, hTs, hTS, hall⟩ :=
    theorem_15_20_flatTrees C hs finite roots pair S cell Lc L hLc hN R' X E CL PF hF
  refine ⟨rd, hδ, B, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hcw, hex, hK, hO, T, hTe, hTs, hTS,
    fun c₀ hc₀ hζ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall c₀ hc₀ hζ
  exact ⟨h1, EntryRouteClassInputs.formAtEveryPrintedTreeMapOneProgram_of
    (hTM rd hδ B hMb hV hT hcr hcl hcov hcovr hor hS hP hw c₀ hc₀ hζ) hF.rootScalar, h2, h3⟩


set_option maxHeartbeats 3000000 in
/-- **Theorem 15.20 as printed at the tests of the cuts of the cell** (the form of one entry, for every tree map whose
nodes are realisable maps of bounded size, at every printed cut under `h`, with one list and one program for all cuts,
the program reading the tree of the tree map with its tensors and labels): at every record frame of the codes of the
verification component at the placement of the cell, the cell premises `B` with the member laws and the inputs `A` of
the route, an atom `c₀` read as one, the family `T` of the lifts of the two-letter parts with the root in its algebra,
and at every such atom the form of one entry at every printed cut for the tree maps of state coupons and the maps
`c(z)` (`EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram`) and for every tree map of realisable nodes of
bounded size, with the printer input of the dictionaries of node tensors (`printInterface`,
`EntryRouteClassInputs.FormAtEveryPrintedTreeMapOneProgram`). -/
theorem theorem_15_20_printed_all {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc)) (hLc : cell.OwnCodesJ Lc)
    (hN : RNatCodes cell (NpC))
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell (NpC) R' (cell.cellFrameSlot (NC) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (NC) Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ (rd : _) (hδ : _) (B : RNatCell.BentCellPremises cell (NpC) R' X E) (Mb : _) (hMb : _) (hV : _) (hT : _)
      (hcr : _) (hcl : _) (hcov : _) (hcovr : _) (hor : _) (hS : _) (hP : _) (hw : _),
      RNatCell.HostCellForm cell (NC) (NpC) R' X E (by kernel_exact B.Cw) ∧
    let A := frameClassInputs (Mb := Mb) rd hδ hF.available hF.support hF.atoms B hMb hV hT hcr hcl hcov hcovr hor hS
      hP hw
    (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
    ∃ (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
      (hO : MatOverL X.L cell.O.res.ι) (T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)),
      HEq T (cell.twoLetterTestsN (cellCodes cell Lc) L R' X E hK hO (cell.testNaturals_ownCodes hLc L R' X E)
        (RNatCell.bentCellOrbit cell (NC) R' X E)) ∧
      T.SlotStable ∧ TestScalar (WireCell.lifts A.C) T (I.datum.adjoinWire A.W).root ∧
      ∀ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 →
        EntryRouteClassInputs.FormAtEveryPrintedCutOneProgram A c₀ ∧
          EntryRouteClassInputs.FormAtEveryPrintedTreeMapOneProgram A c₀
          (printInterface I.laws A.W A.hW · (fun w _ => rays_finite_termOf hF.closure hF.top hF.rays [] w)) ∧ TestScalar (WireCell.lifts A.C) T c₀ ∧
          ∀ e : (I.datum.adjoinWire A.W).Reg → I.L.K, IsPrintedCut (WireCell.lifts A.C) T e →
            PulledBackUnder (W := WireCell.lifts A.C) T c₀ e :=
  theorem_15_20_printed_all_of_treeMaps C hs finite roots pair S cell Lc L hLc hN R' X E CL PF hF
    (fun W hW N => printInterface (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws W hW N
          (fun w _ => rays_finite_termOf hF.closure hF.top hF.rays [] w))
    (frame_formAtEveryPrintedTreeMap C hs finite roots pair S cell Lc L hLc hN R' X E CL PF hF
      (fun W hW N => printInterface (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws W hW N
          (fun w _ => rays_finite_termOf hF.closure hF.top hF.rays [] w))
      (fun rd hδ B Mb hMb hV hT hcr hcl hcov hcovr hor hS hP hw c₀ hc₀ hζ N dict hdict =>
        EntryRouteClassInputs.treePrintersAt_printInterface _ c₀ hc₀ hζ N _ dict hdict))

end SymPlGH.Paper.EntryForm
