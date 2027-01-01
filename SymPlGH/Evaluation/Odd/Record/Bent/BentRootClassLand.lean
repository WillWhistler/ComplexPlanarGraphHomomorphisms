module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentRootClassLaws
public import SymPlGH.Evaluation.Odd.Record.Bent.BentClassCornerLaws
public import SymPlGH.Evaluation.Odd.Record.Bent.BentRootTransportsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSeedMinimal
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberVacuaOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentAdjoinFrame
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCutsTurnedComm
public import SymPlGH.Evaluation.Odd.Record.OwnCodesDiag
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The class corner laws at the classes of the slot translates of the root (Lemmas 15.16, 15.17 and 15.24)

See Section 15.

At the premises of the host of the cell, the classes of the slot translates `α_g h₀` of the root
(`CellBentData.RootClass`) satisfy the laws of the route at the class corners (`CellBentData.rootClass_bentClassLaws`):
the member laws, the passage of the vacua, of the readers of the pieces and of the slot pieces, the closure below the
corners, the cover of the top labels and of the root cut, orthogonality and the scalar corners. The seeds are minimal
available (`minimalAvail_slotAction_root`), a reading atom passes the readers (`CellBentData.atom_passes_readers`) and
the roots of a class transport through the readers (`CellBentData.rootTransports_of_slotParts`) from the data of the
slot pieces at the candidates `e c₀`. At the cell's own codes this gives the class corner laws of the route with the
vacuum of a piece read at its places (`rnatBentClassLawsRoot_of_rootClass`), from the slot data at the candidates
(`RNatBentRootSlotParts`) and the types of the pieces at the class corners (`RNatBentRootClassTypes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped RNatCell.Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb RNatCell.Notation.hWb RNatCell.Notation.Rb
  RNatCell.Notation.lawsb_4 RNatCell.Notation.rdW RNatCell.Notation.AtI_2 RNatCell.Notation.WFPB_3 Notation.SAB
  RNatCell.Notation.lawsW_WFPW_etc

set_option hygiene false in
local notation "SAP" => ((WireCell.lifts (PremI).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremI).hC)
  (Set.range wemb))

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

set_option maxHeartbeats 1600000 in
/-- **The class corner laws at the classes of the slot translates of the root** (Lemmas 15.16, 15.17 and 15.24): at the
premises of the host of the cell, with the data of the slot pieces at the candidates `e c₀`, the classes of the slot
translates of the root satisfy the member laws, pass the vacua, the readers of the pieces and of the slot pieces, are
closed below, cover the top labels and the root cut, are orthogonal and are scalars of the whole lifts. -/
theorem CellBentData.rootClass_bentClassLaws (I : CellBentData Y Np R' X E)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair)
    (hw : I.cw.vacua.ProjRuleOn I.fl.wire (fun {_} f => (WFPW).ORealized R'.ι (lawsW) f))
    (hc₀ : ∀ i, (WFPW).URealized R'.ι (lawsW) (I.c₀ i) ∧
      (WFPW).URealized R'.ι (lawsW) (RecordDatum.oadj (lawsW) (I.c₀ i)))
    (hcounts : FusedSlotCountsAt I.dB X E)
    (hS : ∀ c₀ (hc : (SAP).IsAtom c₀) (e : (Rb).Reg → X.L.K),
      RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) e →
      ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
        (PremI).SlotPartsAt hc ((Rb).prod e c₀) ((Ib).datum.smPieceAt b (some j))) :
    MemberLaws R' X E I.RootClass ∧ (PremI).MemberVacua I.RootClass ∧ (PremI).ClassMates I.RootClass ∧
      (PremI).ClassReaders I.RootClass ∧ (PremI).ClassClosed I.RootClass ∧ (PremI).MemberCover I.RootClass ∧
      (PremI).MemberCoverRoot I.RootClass ∧ (PremI).ClassOrth I.RootClass ∧ (PremI).ClassScalar I.RootClass := by
  have hseed : ∀ g : (Rb).Perms,
      RecordDatum.MinimalAvail (Rb) (cellAvail Y Np R' X E) ((Rb).slotAction g *ᵥ (Rb).root) := fun g =>
    minimalAvail_slotAction_root hav g
  have hpass : ∀ c₀, AtI c₀ → ∀ a, RecordDatum.ocut (Rb) c₀ (rdW a) = RecordDatum.rcut (lawsb) c₀ (rdW a) :=
    fun c₀ hc a => I.atom_passes_readers hc a
  have hT : ∀ c₀ (g : (Rb).Perms), AtI c₀ → I.RootTransports c₀ ((Rb).slotAction g *ᵥ (Rb).root) :=
    fun c₀ g hc => I.rootTransports_of_slotParts rd hδ hav hX hw hc₀ hcounts hS hc (hseed g)
  have hat : ∀ c₀, AtI c₀ → (SAP).IsAtom c₀ := fun c₀ h => by kernel_exact h
  have hta : ∀ c₀, (SAP).IsAtom c₀ → AtI c₀ := fun c₀ h => by kernel_exact h
  have hwB : (PremI).Cw.vacua.ProjRuleOn (PremI).Fl.wire (fun {_} f => (WFPB).ORealized R'.ι (lawsb) f) := by
    kernel_exact hw
  have hRP : (WFPB).RootPieces R'.ι (lawsb) := Np.bendAdjoin_rootPieces R' Y.xfer Y.roots C Y.conj Y.keep X E rd hδ hX
    false (Np.wireCoactionActual Y.xfer Y.roots C Y.conj Y.keep finite false)
  have hcls := I.rootClass_liveTransport hseed hpass hT
  have hci : ∀ {c₀ c : (Rb).Reg → X.L.K}, I.RootClass c₀ c → (Rb).IsCentral c ∧ (Rb).prod c c = c :=
    fun h => I.rootClass_centralIdem hseed hpass hT h
  have hbelow : ∀ c₀ c, I.RootClass c₀ c → (Rb).prod c c₀ = c := by
    intro c₀ c hc
    obtain ⟨ι, _, m, hm, rfl, -, -⟩ := hcls c₀ c hc
    refine RecordDatum.prod_finsum_eq_of_forall m c₀ fun i => ?_
    obtain ⟨h, -, -, -, he⟩ := I.classMember_root hseed (hm i)
    exact (congrArg (fun z => (Rb).prod z c₀) he).symm.trans (((Rb).prod_assoc (lawsb) h c₀ c₀).trans
      ((congrArg ((Rb).prod h) (RecordDatum.LetterAlgebra.IsAtom.idem (hm i).1)).trans he))
  have hVm := (PremI).memberVacua_of_available rd hwB hRP I.ClassMember fun c₀ e he => by
    obtain ⟨h, hm, hhc, hi, he'⟩ := I.classMember_root hseed he
    exact ⟨hat c₀ he.1, h, hhc, hi, hm.2.1, hm.1, he'⟩
  have hmates := I.rootClass_classMates hseed hpass hT (PremI)
  refine ⟨memberLaws_of_classMates R' X E I.RootClass hbelow (fun _ _ h => (hci h).1) (fun _ _ h => (hci h).2)
      hmates,
    (PremI).classVacua_of_members I.ClassMember I.RootClass hVm fun c₀ c hc => ?_, hmates,
    I.rootClass_classReaders hseed hpass hT (PremI), I.rootClass_classClosed hseed hpass hT rd (PremI) hat hwB hRP,
    I.rootClass_cover hseed rd (PremI) hat hta hwB hRP, I.rootClass_cover_root hseed (PremI) hta,
    fun _ _ _ h h' hne => I.rootClass_orth hseed h h' hne,
    fun _ _ h => ⟨I.rootClass_scalar hseed rd (PremI) hat hwB hRP h, I.rootClass_roots hseed rd (PremI) hwB hRP h⟩⟩
  obtain ⟨ι, hι, m, hm, hcm, -, -⟩ := hcls c₀ c hc
  exact ⟨ι, hι, m, hm, hcm⟩

end RNatCell

end HostData

open scoped BentInputs

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Record

open scoped Notation.NC Notation.NpC Notation.EbC Notation.hδC Notation.hcC Notation.lawsC Notation.WFPC Notation.KWC
  Notation.hFC Notation.IbZ_WbZ Notation.RbZ Notation.PremC

with_proofs_inline
/-- **The data of the slot pieces at the candidates at the cell's own codes** (Lemmas 15.17 and 15.18): in the
setting of `RNatBentFrameRest`, at the premises of the host of the cell, every slot piece has its data at every cut
`e c₀` of a reading atom by a minimal available `e`. -/
def RNatBentRootSlotParts : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodes Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (_hHZ : cell.CentreCutsTurned L H) (_hHZc : cell.CentreCutsTurnedComm L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (_hD : cell.OwnDiagIn Lc Cd X.L)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X (EbC))
    (hNC : RNatCell.ChartsNatural cell (NC) R' X (EbC))
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO)
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd),
  (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    ∀ c₀ (hc' : ((RecordDatum.WireCell.lifts (PremC).Cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws (PremC).hC) (Set.range RecordDatum.wemb)).IsAtom c₀) (e : (RbZ).Reg → X.L.K),
      RecordDatum.MinimalAvail (RbZ) (RNatCell.cellAvail cell (NpC) R' X (EbC)) e →
      ∀ (b : Fin (IbZ).datum.letters) (j : Fin ((IbZ).datum.readerCount b)),
        (PremC).SlotPartsAt hc' ((RbZ).prod e c₀) ((IbZ).datum.smPieceAt b (some j))) (BIX)

with_proofs_inline
/-- **The types of the pieces at the classes of the slot translates of the root at the cell's own
codes** (Section 15): in the setting of `RNatBentFrameRest`, at the premises of the host of the cell, the types of the
pieces at the class corners `CellBentData.RootClass` from their member laws, at the vacuum of each piece read at its
places. -/
def RNatBentRootClassTypes : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodes Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (_hHZ : cell.CentreCutsTurned L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X (EbC))
    (hNC : RNatCell.ChartsNatural cell (NC) R' X (EbC))
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO)
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd),
  (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    RNatCell.MemberLaws R' X (EbC) B.data.RootClass →
    (PremC).PieceTypesMem B.data.RootClass (fun e a => RNatCell.HeadsAtOpened.vSel cell H HL LR e a)) (BIX)

with_proofs_inline
/-- **The class corners of the premises of the host of the cell at the cell's own codes**
(Lemmas 15.16, 15.17 and 15.24):
the statement of `RNatBentClassLaws`. -/
def RNatBentClassLawsRoot : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodes Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (_hHZ : cell.CentreCutsTurned L H) (_hHZc : cell.CentreCutsTurnedComm L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (_hD : cell.OwnDiagIn Lc Cd X.L)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X (EbC))
    (hNC : RNatCell.ChartsNatural cell (NC) R' X (EbC))
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO)
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd),
  (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
  ∃ (Mb : ((RbZ).Reg → (IbZ).L.K) → ((RbZ).Reg → (IbZ).L.K) → Prop)
    (vsel : ((RbZ).Reg → (IbZ).L.K) → Fin (IbZ).datum.slotMatePieces → (PremC).Cw.vacua.V)
    (_ : RNatCell.MemberLaws R' X (EbC) Mb) (_ : (PremC).PieceTypesMem Mb vsel),
    (PremC).MemberVacua Mb ∧ (PremC).ClassMates Mb ∧ (PremC).ClassReaders Mb ∧ (PremC).ClassClosed Mb ∧
      (PremC).MemberCover Mb ∧ (PremC).MemberCoverRoot Mb ∧ (PremC).ClassOrth Mb ∧ (PremC).ClassScalar Mb ∧
      ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbZ) e (RecordDatum.wireSmReader (WbZ) (IbZ).laws a) ≠ 0 →
        vsel e a = RNatCell.HeadsAtOpened.vSel cell H HL LR e a) (BIX)

set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in
/-- **The class corner laws at inputs of the host of the cell at the classes of the slot translates of the root**
(Lemmas 15.16, 15.17 and 15.24): `Mb` the classes of the slot translates of the root, `vsel` the vacuum of a
piece read at its places, from the data of the slot pieces at the candidates and the types of the pieces at the class
corners. -/
theorem rnatBentClassLawsRoot_of_rootClass_at
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [inR : Nonempty pair.rightSupport]
    [inL : Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodes Lc)
    (hNc : RNatCodes cell (NpC))
    (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
      X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (_hHZ : cell.CentreCutsTurned L H) (_hHZc : cell.CentreCutsTurnedComm L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (_hD : cell.OwnDiagIn Lc Cd X.L)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X (EbC))
    (hNC : RNatCell.ChartsNatural cell (NC) R' X (EbC))
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO)
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO)
    (hS : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
      ∀ c₀ (hc' : ((RecordDatum.WireCell.lifts (PremC).Cw).scalarLetterAlgebra
          (RecordDatum.WireCell.lifts_laws (PremC).hC) (Set.range RecordDatum.wemb)).IsAtom c₀) (e : (RbZ).Reg → X.L.K),
        RecordDatum.MinimalAvail (RbZ) (RNatCell.cellAvail cell (NpC) R' X (EbC)) e →
        ∀ (b : Fin (IbZ).datum.letters) (j : Fin ((IbZ).datum.readerCount b)),
          (PremC).SlotPartsAt hc' ((RbZ).prod e c₀) ((IbZ).datum.smPieceAt b (some j)))
    (hP : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
      RNatCell.MemberLaws R' X (EbC) B.data.RootClass →
      (PremC).PieceTypesMem B.data.RootClass (fun e a => RNatCell.HeadsAtOpened.vSel cell H HL LR e a)) :
    ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    ∃ (Mb : ((RbZ).Reg → (IbZ).L.K) → ((RbZ).Reg → (IbZ).L.K) → Prop)
      (vsel : ((RbZ).Reg → (IbZ).L.K) → Fin (IbZ).datum.slotMatePieces → (PremC).Cw.vacua.V)
      (_ : RNatCell.MemberLaws R' X (EbC) Mb) (_ : (PremC).PieceTypesMem Mb vsel),
      (PremC).MemberVacua Mb ∧ (PremC).ClassMates Mb ∧ (PremC).ClassReaders Mb ∧ (PremC).ClassClosed Mb ∧
        (PremC).MemberCover Mb ∧ (PremC).MemberCoverRoot Mb ∧ (PremC).ClassOrth Mb ∧ (PremC).ClassScalar Mb ∧
        ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbZ) e (RecordDatum.wireSmReader (WbZ) (IbZ).laws a) ≠ 0 →
          vsel e a = RNatCell.HeadsAtOpened.vSel cell H HL LR e a := by
  intro hc hw hc₀
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    B.data.rootClass_bentClassLaws rd hδ hav hsupp hw hc₀ hc (hS hc hw hc₀)
  exact ⟨_, fun e a => RNatCell.HeadsAtOpened.vSel cell H HL LR e a, h1, hP hc hw hc₀ h1, h2, h3, h4, h5, h6, h7, h8,
    h9, fun _ _ _ _ _ => rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The class corner laws at the cell's own codes at the classes of the slot translates of the
root** (Lemmas 15.16, 15.17 and 15.24): `Mb` the classes of the slot translates of the root, `vsel`
the vacuum of a piece read at its
places, from the data of the slot pieces at the candidates and the types of the pieces at the class corners. -/
theorem rnatBentClassLawsRoot_of_rootClass (hS : RNatBentRootSlotParts) (hP : RNatBentRootClassTypes) :
    RNatBentClassLawsRoot := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ
  have h₁ := kapp% (@hS) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L (@J) @hLc @hNc @hper
    @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO @hR @hE @hD @hav @hsupp @hN @hNe @hNm @hNu
    @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ
  have h₂ := kapp% (@hP) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L (@J) @hLc @hNc @hper
    @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hK @hO @hR @hE @hav @hsupp @hN @hNe @hNm @hNu @hZ
    @hcore @hNB @hNC @hnat @Rr @rd @hδ
  bix_let B
  kernel_exact kapp% (@rnatBentClassLawsRoot_of_rootClass_at) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL
    @S @cell @Lc @L (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hHZ @hHZc @hK @hO @hR
    @hE @hD @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ B h₁ h₂

end SymPlGH.Evaluation.Odd.Record
