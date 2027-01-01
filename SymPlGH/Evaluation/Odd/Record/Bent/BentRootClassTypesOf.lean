module

public import SymPlGH.Util.LandApp
public import SymPlGH.Evaluation.Odd.Record.Bent.BentRootClassLand
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentClassLand
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentLandOutputLeftOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedStarDiag
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberPieceTypes
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotPartsCand
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The types of the pieces at the class corners of the slot translates of the root (Section 15)

Lemmas 15.17, 15.18 and 15.24 (each copy has a unique surviving transported index; the blocks are looked up per
member at the root corner, by the transport `h Y = Y k`; the type is fixed along live transport).

The landing of the blocks on the live slot pieces at the members of a family of central cuts below atoms needs no
position of copied points: from the left output pins and an independent right block, the operator data, the block
scalars, one surviving block and the readings of the blocks on the parts of the pieces hold at every such family
(`rnatBentPartReadsAt_of_landRight`). At the corners of the classes of the slot translates of the root below an atom
`c₀`, the member laws of the classes give the transport of the corners along the readers read through the mates, the
mirror laws of the turned actions hold at every cell (`rnatBentTurnedStar_diag`), and the place chain gives the
per-piece position law at the corners. The types of the pieces at the corners follow
(`CellBentData.pieceTypesMem_of_family`, `rnatBentRootClassTypes_of_landRight`).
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

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped RNatCell.Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb RNatCell.Notation.Rb RNatCell.Notation.hWb
  RNatCell.Notation.AtI_2 RNatCell.Notation.lawsW_WFPW_etc

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

set_option maxHeartbeats 8000000 in
/-- **The types of the pieces at the members of a relation from the position law at families with the transport of
the mates** (Lemmas 15.17 and 15.24): at the premises of the host of the cell, for a
relation of members with the member laws and a vacuum of the pieces equal on a piece and the piece of its slot, if the
per-piece position law at the vacua of the slots holds at every family of central self-adjoint cuts below atoms that is
carried to itself by the readers read through the mates, then every live piece at a member has the type of its vacuum,
its two positions and the incidence of the corner type. -/
theorem CellBentData.pieceTypesMem_of_family (I : CellBentData Y Np R' X E)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair)
    (hw : I.cw.vacua.ProjRuleOn I.fl.wire (fun {_} f => (WFPW).ORealized R'.ι (lawsW) f))
    (hc₀ : ∀ i, (WFPW).URealized R'.ι (lawsW) (I.c₀ i) ∧
      (WFPW).URealized R'.ι (lawsW) (RecordDatum.oadj (lawsW) (I.c₀ i)))
    (hcounts : FusedSlotCountsAt I.dB X E)
    (Mb : ((Rb).Reg → X.L.K) → ((Rb).Reg → X.L.K) → Prop)
    (hMb : MemberLaws R' X E Mb)
    (v : ((Rb).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → I.cw.vacua.V)
    (hv : ∀ e a, v e ((Ib).datum.slotOfPiece a) = v e a)
    (hP : ∀ At : ((Rb).Reg → X.L.K) → Prop,
      (∀ e, At e → (Rb).IsCentral e) →
      (∀ e, At e → (Rb).star e = e) →
      (∀ e, At e → ∃ c, (AtI c) ∧ (Rb).prod e c = e) →
      I.ClassTransport At →
      I.PiecePosLawsMem At (fun e a => v e ((Ib).datum.slotOfPiece a)) I.turnedTL I.turnedTR) :
    (PremI).PieceTypesMem Mb v := by
  refine (PremI).pieceTypesMem_of_posLaws Mb v
    (fun c e he => ⟨hMb.below c e he, hMb.central c e he⟩)
    (fun _ hc => (PremI).exists_inc_above hc) ?_
  intro c hc _ e he a ha
  have ht : I.ClassTransport (Mb c) := hMb.transport c
  have hc' : AtI c := by kernel_exact hc
  have hp := hP (Mb c) (hMb.central c) (fun _ h => MemberLaws.star R' X E hMb h)
    (fun r hr => ⟨c, hc', hMb.below c r hr⟩) ht
  have eqv : (fun r a => v r ((Ib).datum.slotOfPiece a)) = v := funext fun r => funext (hv r)
  have hp' := Eq.mp (congrArg (fun u => I.PiecePosLawsMem (Mb c) u I.turnedTL I.turnedTR) eqv) hp
  kernel_exact hp' e he a ha

/-- **The per-piece position law at the vacua of the slots at every family carried to itself by the mates**: at every
family of central self-adjoint cuts below atoms that is carried to itself by the readers read through the mates, the
per-piece position law for the turned actions of the blocks at the vacuum of the slot of each piece. -/
def CellBentData.FamilyAtVsel (I : CellBentData Y Np R' X E) : Prop :=
  ∀ At : ((Rb).Reg → X.L.K) → Prop,
      (∀ e, At e → (Rb).IsCentral e) →
      (∀ e, At e → (Rb).star e = e) →
      (∀ e, At e → ∃ c, (AtI c) ∧ (Rb).prod e c = e) →
      I.ClassTransport At →
      I.PiecePosLawsMem At (fun e a => I.vsel e ((Ib).datum.slotOfPiece a)) I.turnedTL I.turnedTR

/-- **The types of the pieces at the members at the vacua of the data** (Section 15): as
`CellBentData.pieceTypesMem_of_family` at the vacuum `I.vsel`, with the position law given at data `J` equal to `I`. -/
theorem CellBentData.pieceTypesMem_of_familyAtVsel (I : CellBentData Y Np R' X E)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair)
    (hw : I.cw.vacua.ProjRuleOn I.fl.wire (fun {_} f => (WFPW).ORealized R'.ι (lawsW) f))
    (hc₀ : ∀ i, (WFPW).URealized R'.ι (lawsW) (I.c₀ i) ∧
      (WFPW).URealized R'.ι (lawsW) (RecordDatum.oadj (lawsW) (I.c₀ i)))
    (hcounts : FusedSlotCountsAt I.dB X E)
    (Mb : ((Rb).Reg → X.L.K) → ((Rb).Reg → X.L.K) → Prop)
    (hMb : MemberLaws R' X E Mb)
    (hv : ∀ e a, I.vsel e ((Ib).datum.slotOfPiece a) = I.vsel e a)
    (J : CellBentData Y Np R' X E) (eq : J = I) (hP : J.FamilyAtVsel) :
    (PremI).PieceTypesMem Mb I.vsel := by
  subst J
  exact I.pieceTypesMem_of_family rd hδ hav hX hw hc₀ hcounts Mb hMb I.vsel hv hP

end RNatCell

end HostData

open scoped BentInputs
open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Record
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.FIC Notation.hFC
  Notation.vSC_2

set_option hygiene false in
local notation "vSP" => (fun (c : (X.bendWireDatum (EbC) false).Reg → X.L.K)
  (a : Fin (X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) =>
    (RNatCell.HeadsAtOpened.vSel cell H HL LR c a : (bic_of% hBIC).data.cw.vacua.V))

open scoped Notation.HostC Notation.PremC

set_option maxHeartbeats 8000000 in
/-- **The readings of the blocks on the parts of the pieces at the members of a family of central cuts below atoms, at
the cell's own codes** (Lemma 15.17): as `RNatBentPartReadsClass`, for every family of central cuts
each below an atom of the scalars passing the embedded letters. -/
stmt_def RNatBentPartReadsAt : Prop :=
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
    (At : ((X.bendWireDatum (EbC) false).Reg → X.L.K) → Prop)
    (hAc : ∀ e, At e → (X.bendWireDatum (EbC) false).IsCentral e)
    (hAt : ∀ e, At e → ∃ c, ((RecordDatum.WireCell.lifts (BIC).data.cw).scalarLetterAlgebra
      (RecordDatum.WireCell.lifts_laws (BIC).data.laws) (Set.range RecordDatum.wemb)).IsAtom c ∧
        (X.bendWireDatum (EbC) false).prod c e = e),
  ∃ (κ : Type) (_ : Fintype κ)
    (sJ : Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) →
      Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a))))
    (pos : Fin ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) → κ),
    (BIC).data.PartReadsAt At
      (fun c₀ a => vSC c₀ ((X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotOfPiece a))
      (BIC).data.turnedTL (BIC).data.turnedTR κ pos

open Lean Meta Elab Tactic in
/-- `bic_def B`: the inputs of the host of the cell (`RNatCell.CellBentInputs`, as the notation `BIC` builds them)
occurring in the goal, as a local definition `B`. The inputs are read off the goal
and not elaborated again. -/
local elab "bic_def " n:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some a := ty.find? (fun x => x.isAppOfArity `id 2 && !x.hasLooseBVars &&
        (x.getArg! 0).isAppOf ``SymPlGH.Evaluation.Odd.Record.RNatCell.CellBentInputs)
      | throwError "bic_def: no inputs of the host of the cell in the goal"
    let g' ← g.define n.getId (← inferType a) a
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']
open scoped Notation.vSB


set_option maxHeartbeats 8000000 in
/-- **The readings of the blocks on the parts of the pieces at the members of a family of central cuts below atoms from
the right block landing** (Section 15): the left
output pins hold at every cell and the right block lands independently of it, so every live slot piece at a member has
its landing pair at the vacuum of its slot (`RNatCell.HeadsAtOpened.vSel_slotOfPiece`); the operator data, the block
scalars, one surviving block and the readings of the blocks follow. No position of copied points is read. -/
theorem rnatBentPartReadsAt_of_landRight (hRt : RNatBentLandOutputRight) : RNatBentPartReadsAt := by
  classical
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc hAt
  bic_def BI
  have hP : RNatBentMemberLandPairAt :=
    @rnatBentMemberLandPairAt_of @rnatBentLandOutputLeft_holds @hRt
  have hw := ownCodes_centre_word hLc
  have hm : ∀ e, At e → ∀ (b : Fin (FIC).datum.letters) (j : Fin ((FIC).datum.readerCount b)),
      RecordDatum.ocut (X.bendWireDatum (EbC) false) e (BI.data.rdW ((FIC).datum.smPieceAt b (some j))) ≠
        0 →
      RNatCell.CopyMemberLandPair cell (NpC) R' X (EbC) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
        RNatSort.centre hZ (hFC) Rr e (BI.data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
        (BI.data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
        (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j)))
        (vSB e ((FIC).datum.slotOfPiece ((FIC).datum.smPieceAt b (some j)))) rfl := by
    intro e he b j ha
    have h0 := kapp% (@hP) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc hNc hper Hz hLz Cd k' R' X
      hmem H HL LR hHA hcnt hHZ hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc hAt e he b j ha hw
    have hv := RNatCell.HeadsAtOpened.vSel_slotOfPiece cell H HL LR e ((FIC).datum.smPieceAt b (some j))
    kernel_exact kapp% (@Eq.ndrec.{0,1}) BI.data.cw.vacua.V
      (vSB e ((FIC).datum.smPieceAt b (some j))) (fun u : BI.data.cw.vacua.V =>
      RNatCell.CopyMemberLandPair cell (NpC) R' X (EbC) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
        RNatSort.centre hZ (hFC) Rr e (BI.data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
        (BI.data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
        (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) u rfl)
      h0 (vSB e ((FIC).datum.slotOfPiece ((FIC).datum.smPieceAt b (some j)))) hv.symm
  have hNs := app_unchecked% (@RNatCell.cellLandNaturals_own) q P Rp D (2 ^ s)
    (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell Lc hLc L Cd k' R' X (EbC)
  have hob8 := app_unchecked% (@RNatCell.cellTurnedModLaws_own) q P Rp D (2 ^ s)
    (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell Lc hLc L Cd k' R' X (EbC) hK hO hNB hNC
  have hI := hHA.imgInField_cell (RNatCell.imgInField_extendedReadersOfOpened X (J R').1.toOpenedCompReaders hmem
    ((J R').2.1 X) hR hE) hR hE
  have hpos := (fun c => H.refined_readerCount_pos HL (ComplexRecordData.rdim_pos_of_minimalAvailableProj hav) c)
  have hX := RecordDatum.WireCell.record_laws (RNatCell.CellBentData.laws BI.data)
  have hpivN := X.adjoinWireDatum_pivotalBends' (EbC) false
  have hsn := RecordDatum.adjoinWire_snake
    (X.fusedBend_snakeSys (EbC).srt (EbC).rs (EbC).readerL)
    (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL)
      (X.fusedWire_lawsSys (EbC).srt (EbC).rs (EbC).readerL false))
  have hl := kapp% (X.bendWirePair_laws R' (EbC)) hsn hpivN (by kernel_refl)
  have hops : ∀ e, At e → ∀ (b : Fin (FIC).datum.letters) (j : Fin ((FIC).datum.readerCount b)),
      RecordDatum.ocut (X.bendWireDatum (EbC) false) e (BI.data.rdW ((FIC).datum.smPieceAt b (some j))) ≠
        0 →
      RNatCell.CopyMemberOps cell (NpC) R' X (EbC) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
        RNatSort.centre hZ (hFC) Rr e (BI.data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
        (BI.data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
        (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j)))
        (vSB e ((FIC).datum.slotOfPiece ((FIC).datum.smPieceAt b (some j)))) rfl := by
    intro e he b j ha
    have hob16 := kapp% hm e he b j ha
    have hblk := land_app% (app_unchecked% (@RNatCell.cellBent_turnedCutUnit_blocks) q P Rp D (2 ^ s)
      (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell (NC) (NpC) Cd k' R' X (EbC) hK hO hN
      (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ (rest_field% Rr) Rr) (hX) (hE)
      (hob8.choose) (hob8.choose_spec) (hNB) (hNC)
      (vSB e ((FIC).datum.slotOfPiece ((FIC).datum.smPieceAt b (some j)))) (by kernel_refl)
    kernel_exact (land_app% (app_unchecked% (@RNatCell.copyMemberOps_of_landPair) q P Rp D (2 ^ s)
      (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell (NC) (NpC) Cd k' R' X (EbC) hK hO hN
      (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ (rest_field% Rr) Rr) (hX) (hNB)
      (hNC) (hNs.1) (hNs.2.1) ((RNatCell.cupWire_actual cell)) (hpivN)
      ((X.bendWirePairW R' (EbC) hsn)) (hl.1) (e)
      (BI.data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
      (BI.data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
      (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j)))
      (vSB e ((FIC).datum.slotOfPiece ((FIC).datum.smPieceAt b (some j)))) (by kernel_refl)
      ((BI.data.copies_ne_zero (hAc e he) ((FIC).datum.smPieceAt b (some j)) ha))
      (hblk.1) (hblk.2) hob16.choose (hob16.choose_spec.choose_spec.1) hob16.choose_spec.choose
      (hob16.choose_spec.choose_spec.2))
  have hBS := kapp% (RNatCell.cellBentInputs_blockScalars_of_ops_at cell (NpC) R' X (EbC)) hK hO hN
    (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ (hFC) Rr
    (fun (c : (X.bendWireDatum (EbC) false).Reg → X.L.K) (a : Fin (FIC).datum.slotMatePieces) =>
      vSB c ((FIC).datum.slotOfPiece a))
    BI.hsym BI.hcpass BI.hbp BI.hbpw BI.hbp_p hNB hNC
    hNs.1 hNs.2.1 At hAc
    (fun (c : (X.bendWireDatum (EbC) false).Reg → X.L.K) (a : Fin (FIC).datum.slotMatePieces) =>
      vSB c ((FIC).datum.slotOfPiece a)) hops
  have hSB := RNatCell.CellBentData.survivingBlocksAt_of_blockScalars _ hI hpos _ hAc _ _ _ hBS
  have hob19 := RNatCell.CellBentData.partReadsAt_of_survivingBlocksAt _ _ hAc _ _ _ hSB
  take_parts hob19 => pos hPR
  exact kex% BI.data.ι (inferInstance : Fintype BI.data.ι) (fun _ => Sum.inl false) (fun a => Prod.fst (α := Fin
    (Fintype.card (Cd.X (Sum.inl false))))
    (β := Fin (Fintype.card (Cd.X (Sum.inl true)))) (vSB (fun _ => 0) a)) pos hPR

set_option maxHeartbeats 8000000 in
/-- **The types of the pieces at the classes of the slot translates of the root from the right block landing**
(Section 15): at an atom `c₀`, the corners of the classes
below `c₀` are central, self-adjoint and below `c₀`, and are carried to one another by the readers read through the
mates (the member laws of the classes). The readings of the blocks at the corners (`rnatBentPartReadsAt_of_landRight`)
and the mirror laws of the turned actions (`rnatBentTurnedStar_diag`) give the per-piece position law at the corners
through the place chain, and with it the types of the pieces. -/
theorem rnatBentRootClassTypes_of_landRight (hRt : RNatBentLandOutputRight) : RNatBentRootClassTypes := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ h1
  have hPR := kapp% (@rnatBentPartReadsAt_of_landRight) (@hRt) q P Rp D s C hs finite roots pair inR inL S cell Lc L
    (@J)
    hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC
      hnat Rr
  have hBIC := hPR
  have hTM := kapp% (@rnatBentTurnedMirrors_of_star) (@rnatBentTurnedStar_diag) q P Rp D s C hs finite roots pair inR
    inL S
    cell Lc L (@J) hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore
      hNB
    hNC hnat Rr
  have hI := hHA.imgInField_cell (RNatCell.imgInField_extendedReadersOfOpened X (J R').1.toOpenedCompReaders hmem
    ((J R').2.1 X) hR hE) hR hE
  have hpos := (fun c => H.refined_readerCount_pos HL (ComplexRecordData.rdim_pos_of_minimalAvailableProj hav) c)
  have hpl : ∀ At : ((X.bendWireDatum (EbC) false).Reg → X.L.K) → Prop,
      (∀ e, At e → (X.bendWireDatum (EbC) false).IsCentral e) →
      (∀ e, At e → (X.bendWireDatum (EbC) false).star e = e) →
      (∀ e, At e → ∃ c, ((RecordDatum.WireCell.lifts (bic_of% hBIC).data.cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws (bic_of% hBIC).data.laws) (Set.range RecordDatum.wemb)).IsAtom c ∧
          (X.bendWireDatum (EbC) false).prod e c = e) →
      (bic_of% hBIC).data.ClassTransport At →
      (bic_of% hBIC).data.PiecePosLawsMem At (fun c a => vSP c ((FIC).datum.slotOfPiece a)) (bic_of% hBIC).data.turnedTL
        (bic_of% hBIC).data.turnedTR := by
    intro At hAc hAs hAb hTr
    have hAt : ∀ e, At e → ∃ c, ((RecordDatum.WireCell.lifts (bic_of% hBIC).data.cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws (bic_of% hBIC).data.laws) (Set.range RecordDatum.wemb)).IsAtom c ∧
          (X.bendWireDatum (EbC) false).prod c e = e :=
      fun e he => (hAb e he).elim fun c hc => ⟨c, hc.1,
        (RecordDatum.prod_comm_of_central (((RecordDatum.WireCell.lifts (bic_of% hBIC).data.cw).scalarLetterAlgebra
          (RecordDatum.WireCell.lifts_laws (bic_of% hBIC).data.laws) (Set.range RecordDatum.wemb)).letterCentral
            hc.1.1).1
            e).trans hc.2⟩
    have hob20 := kapp% hPR At hAc hAt
    take_parts hob20 => κ hob21
    take_parts hob21 => hpt22 hob23
    take_parts hob23 => sJ hob24
    take_parts hob24 => i hob25
    take_parts hob25 => pos hP
    have hMT := (bic_of% hBIC).data.memberMateTransport_of_classTransport At vSP (fun _ _ _ => rfl) hTr
    have hU := RNatCell.CellBentData.unitReadsAt_of_partReadsAt _ _ _ _ _ κ pos hP
    have hRd := RNatCell.CellBentData.placeReadsAt_of_unitReadsAt _ _ _ _ _ sJ i κ pos hU
    have hV := RNatCell.CellBentData.positionVectorLaws_placeUnitVec (bic_of% hBIC).data (hLc.family_P L) sJ i pos
    have hob26 := RNatCell.CellBentData.placePositionLawsAt_of_readsAt _ _ _ _ _ sJ i _ _ hV hRd
    take_parts hob26 => σL hob27
    take_parts hob27 => σR hL
    have hob28 := RNatCell.CellBentData.placeLawsAt_of_positionLawsAt _ _ _ _ _ sJ i _ _ σL σR hL
    take_parts hob28 => aL hob29
    take_parts hob29 => aR hA
    have hMt := RNatCell.CellBentData.pieceMateFactsMem_turned (bic_of% hBIC).data At
      (fun c a => vSP c ((FIC).datum.slotOfPiece a)) (kcast% hMT) (kcast% hTM)
    have r := RNatCell.CellBentData.piecePosLawsMem_of_placeInputsAt (bic_of% hBIC).data At
      (fun e he => ⟨hAc e he, hAs e he⟩) hAb (fun c a => vSP c ((FIC).datum.slotOfPiece a))
      ⟨kcast% hI, kcast% hpos, fun a => kcast% (X.bendWire_smReader_oadj (EbC) a),
        ⟨κ, hpt22, sJ, i, placeUnitVec (NC).family sJ pos, placeUnitVec (NC).family sJ pos, aL, aR, σL, σR,
          kcast% hA⟩, kcast% hMt⟩
    kernel_exact r
  have hT : ((bix_of% hc).data.premises rd hδ hsupp ((bix_of% hc).data.readers rd hδ hsupp hw)
      ((bix_of% hc).data.physVacua rd hδ hav hsupp hc₀) hc).PieceTypesMem (bix_of% hc).data.RootClass (bix_of%
        hc).data.vsel :=
    (bix_of% hc).data.pieceTypesMem_of_familyAtVsel rd hδ hav hsupp hw hc₀ hc (bix_of% hc).data.RootClass h1
    (fun e a => by kernel_exact RNatCell.HeadsAtOpened.vSel_slotOfPiece cell H HL LR e a) (bic_of% hBIC).data
    (by kernel_refl)
    (by kernel_exact hpl)
  kernel_exact @hT

end SymPlGH.Evaluation.Odd.Record
