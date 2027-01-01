module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadersMemCellZ
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWholeTurnedCell
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsTyMem
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The laws of the turned pair actions at the members at any type, at the cell's own codes (Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

At the cell's own codes whose head cuts are refined by the turned action of the centre, for every lawful family of
members below the corners, choice of vacua and types of the pieces at the members: the host pair laws at every type
at the vacuum of a member whose cut units fix the piece (`RNatBentTurnedLawsTyZMem`), from the module laws of the
whole turned actions (`rnatBentWholeTurnedLaws_cell`) and the commutation of the readers cut by the members with the
whole turned actions (`rnatBentTurnedLawsTyZMem_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs Kronecker

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts


open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC
  Notation.PremB_PremC Notation.IbZ_WbZ Notation.RbZ_lawsbZ

/-- **The laws of the turned pair actions at the members at any type at the cell's own codes whose head cuts are
refined by the turned action of the centre** (Lemmas 15.17 and 15.24)
(`RNatCell.BentCellPremises.TurnedLawsTy`). -/
def RNatBentTurnedLawsTyZMem : Prop :=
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
    (hD : cell.OwnDiagIn Lc Cd X.L)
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
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
    (Mb : ((RbZ).Reg → (IbZ).L.K) → ((RbZ).Reg → (IbZ).L.K) → Prop) (hMb : RNatCell.MemberLaws R' X (EbC) Mb)
    (hVac : ∀ c₀ e, Mb c₀ e → ∀ v, RecordDatum.ocut (RbZ) e ((PremB).Cw.vacua.e v) =
      RecordDatum.rcut (lawsbZ) e ((PremB).Cw.vacua.e v))
    (vsel : ((RbZ).Reg → (IbZ).L.K) → Fin (IbZ).datum.slotMatePieces → (PremB).Cw.vacua.V)
    (hpiece : (PremB).PieceTypesMem Mb vsel)
    (hvsel : ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbZ) e (RecordDatum.wireSmReader (WbZ) (IbZ).laws a) ≠ 0 →
      vsel e a = RNatCell.HeadsAtOpened.vSel cell H HL LR e a),
  (PremB).TurnedLawsTy Mb vsel) (BIX)


/-- **The laws of the turned pair actions at the members at any type at the cell's own codes** (Lemmas 15.17 and 15.24):
from the commutation of the readers cut by the members with the whole turned left and right actions, with the module
laws of the whole turned actions of the cell. -/
theorem rnatBentTurnedLawsTyZMem_of (hL : RNatBentWholeReadersLeftZMem) (hR : RNatBentWholeReadersRightZMem) :
    RNatBentTurnedLawsTyZMem := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hHZc hK hO hR' hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ Mb hMb hVac vsel hpiece hvsel
  have hW := kapp% (@rnatBentWholeTurnedLaws_cell) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc
    hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK hO hR' hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd
    hδ hc hw hc₀
  have hl := kapp% (@hL) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc
    hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hK hO hR' hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC
    hnat Rr rd hδ hc hw hc₀ Mb
    (@hMb) (@hVac) vsel (@hpiece) (@hvsel)
  have hr := kapp% (@hR) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc
    hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hK hO hR' hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC
    hnat Rr rd hδ hc hw hc₀ Mb
    (@hMb) (@hVac) vsel (@hpiece) (@hvsel)
  kernel_exact RNatCell.BentCellPremises.turnedLawsTy_of_wholeMem _ Mb vsel @hpiece (by kernel_exact @hW)
    (by kernel_exact @hl) (by kernel_exact @hr)

end SymPlGH.Evaluation.Odd.Record
