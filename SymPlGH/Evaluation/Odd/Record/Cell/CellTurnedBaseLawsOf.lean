module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCrossOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWholeTurnedBase
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentInputsBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCrossDiag
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The turned base laws of the host of the cell (Lemma 15.17)

Lemmas 15.16 and 15.17 and Section 15.

At the premises of the host of the cell built from its inputs (`RNatCell.CellBentInputs`), the projection, the
product and the passages of the host at a vacuum are the slot twists, by the permutation carrying the base pair to the
vacuum, of the realized uncut host and of its passages through the letters; the passages and the charts of the blocks
are the slot twists of the realized passages of the blocks and of their realized charts. The base data are bimodule
maps, the braided-opposite product of the base host is `ξ` times the crossed product of the blocks through the realized
native twist (`RNatCell.cellHost_crossedLaw_bent`), and when the base turned actions are modules for that crossed
product (`RNatCell.CellTurnedModLaws`) the premises have their turned base laws
(`RNatCell.CellBentInputs.turnedBaseLaws`). At the cell's own codes: `rnatBentTurnedBaseLaws_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Rb_3 Notation.lawsb_3 Notation.dWb Notation.KW Notation.PW Notation.Ob_2

/-- **The base turned actions of the host of the cell are modules for the crossed product of its blocks**
(Lemma 15.17): for some `c` with `ξ c² = a`, the turned left actions on `d` and the turned right
actions on `dᵛ` of the realized passages and charts of the two blocks are modules for the crossed product of `c` times
the realized self-passages of the vacua followed by their products through the realized native twist. -/
def CellTurnedModLaws (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) (hA : CellHostCrossInputs Y N R' X E) (ξ : X.L.K) : Prop :=
  ∃ c : X.L.K, ξ * (c * c) = X.ι (KW).a_field.choose ∧
    RecordDatum.OLeftModLaw (lawsb)
      (RecordDatum.ocrossedMul (lawsb) (cellBentTwist₀ hK hO hA) (cellBentBlockMul₀ hK hO hA c true)
        (cellBentBlockMul₀ hK hO hA c false))
      (RecordDatum.otensorAct (lawsb)
        (RecordDatum.baseTurnD (lawsb) dWb (rfl : (Rb).dual ((Rb).dual dWb) = dWb)
          (bentPassD₀ Y N R' X E hK hO true) (cellChartRec Y N R' X E hK hO true))
        (RecordDatum.baseTurnD (lawsb) dWb (rfl : (Rb).dual ((Rb).dual dWb) = dWb)
          (bentPassD₀ Y N R' X E hK hO false) (cellChartRec Y N R' X E hK hO false))) ∧
    RecordDatum.ORightModLaw (lawsb)
      (RecordDatum.ocrossedMul (lawsb) (cellBentTwist₀ hK hO hA) (cellBentBlockMul₀ hK hO hA c true)
        (cellBentBlockMul₀ hK hO hA c false))
      (RecordDatum.otensorActR (lawsb)
        (RecordDatum.baseTurnDv (lawsb) dWb (rfl : (Rb).dual ((Rb).dual dWb) = dWb)
          (bentPassDv₀ Y N R' X E hK hO true) (cellChartRec Y N R' X E hK hO true))
        (RecordDatum.baseTurnDv (lawsb) dWb (rfl : (Rb).dual ((Rb).dual dWb) = dWb)
          (bentPassDv₀ Y N R' X E hK hO false) (cellChartRec Y N R' X E hK hO false)))

/-- **The turned base laws of the premises of the host of the cell from its inputs** (Lemma 15.17): when the passages
and charts of the blocks at every vacuum are the slot twists of the realized passages and charts, the passages and
charts are natural, the crossed product of the host has its inputs and the base turned actions are modules for it at the
turned scale. -/
theorem CellBentInputs.turnedBaseLaws {hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K}
    {hO : MatOverL X.L Y.O.res.ι} (I : CellBentInputs Y Np R' X E hK hO)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
    (hX : X.SupportRecord pair) (hrdV : I.data.cw.vacua.Readers I.data.rdW)
    (hPV : I.data.cw.vacua.PhysVacua I.data.pfb) (hcounts : FusedSlotCountsAt I.data.dB X E)
    (hpD : ∀ v b, I.bp.passD v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (bentPassD₀ Y N R' X E hK hO b))
    (hpDv : ∀ v b, I.bp.passDv v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (bentPassDv₀ Y N R' X E hK hO b))
    (hc : ∀ v b, I.bp.chart v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y N R' X E hK hO b))
    (hNB : BlockPassesNatural Y N R' X E) (hNC : ChartsNatural Y N R' X E) (hA : CellHostCrossInputs Y N R' X E)
    (hT : CellTurnedModLaws hK hO hA (cellTurnedScale Y X)) :
    (I.data.premises rd hδ hX hrdV hPV hcounts).TurnedBaseLaws := by
  obtain ⟨c, hξc, hL, hR⟩ := hT
  have hN₀ := cellHost_crossedLaw_bent hK hO hA (cellSrcUL Y X) (cellTurnedScale Y X) c hξc
  have he₀ := (obimod_cellHostE Y N R' X E hK hO (KW) I.hNe).1
  have hm₀ := (obimod_cellHostMul Y N R' X E hK hO (KW) I.hNm).1
  have hp₀ := fun b => obimod_bentPassD₀ Y N R' X E hK hO b (hNB b true)
  have hq₀ := fun b => obimod_bentPassDv₀ Y N R' X E hK hO b (hNB b false)
  have hF₀ := fun b => obimod_toBend N R' X E (obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) (hNC b))
  have hκ₀ := obimod_cellBentTwist₀ hK hO hA
  have h₁₀ := obimod_cellBentBlockMul₀ hK hO hA c true
  have h₂₀ := obimod_cellBentBlockMul₀ hK hO hA c false
  exact kex% (fun v => (Ob).shift v) (cellHostE Y N R' X E hK hO (KW)) (cellHostMul Y N R' X E hK hO (KW))
    (fun c' => cellWirePass₀ Y N R' X E hK hO (KW) (PW) (cellSrcUL Y X) c')
    (fun b => bentPassD₀ Y N R' X E hK hO b) (fun b => bentPassDv₀ Y N R' X E hK hO b)
    (fun b => cellChartRec Y N R' X E hK hO b) (cellBentTwist₀ hK hO hA) (cellBentBlockMul₀ hK hO hA c true)
    (cellBentBlockMul₀ hK hO hA c false)
    (fun (v : I.data.cw.vacua.V) =>
      @rfl _ (RecordDatum.otwist (lawsb) ((Ob).shift v) (cellHostE Y N R' X E hK hO (KW))))
    (fun (v : I.data.cw.vacua.V) =>
      @rfl _ (RecordDatum.otwist (lawsb) ((Ob).shift v) (cellHostMul Y N R' X E hK hO (KW))))
    (fun (v : I.data.cw.vacua.V) (c' : Fin (Rb).letters) => @rfl _ (RecordDatum.otwist (lawsb) ((Ob).shift v)
      (cellWirePass₀ Y N R' X E hK hO (KW) (PW) (cellSrcUL Y X) c'))) hpD hpDv hc he₀ hm₀
    hp₀ hq₀ hF₀ hκ₀ h₁₀ h₂₀ hN₀ hL hR

include Np in
/-- **The turned base laws of the premises of the host of the cell from its inputs, at the readers and physical
vacua of the inputs** (`CellBentInputs.turnedBaseLaws`). -/
theorem CellBentInputs.turnedBaseLaws_at {hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K}
    {hO : MatOverL X.L Y.O.res.ι} (I : CellBentInputs Y Np R' X E hK hO) (hcounts : FusedSlotCountsAt I.data.dB X E)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
    (hX : X.SupportRecord pair)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hw : I.data.cw.vacua.ProjRuleOn I.data.fl.wire
      (fun {_} f => (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).ORealized R'.ι (lawsb) f))
    (hc₀ : ∀ i, (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).URealized R'.ι (lawsb)
      (I.data.c₀ i) ∧ (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).URealized R'.ι (lawsb)
        (RecordDatum.oadj (lawsb) (I.data.c₀ i)))
    (hpD : ∀ v b, I.bp.passD v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (bentPassD₀ Y N R' X E hK hO b))
    (hpDv : ∀ v b, I.bp.passDv v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (bentPassDv₀ Y N R' X E hK hO b))
    (hc : ∀ v b, I.bp.chart v b = RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y N R' X E hK hO b))
    (hNB : BlockPassesNatural Y N R' X E) (hNC : ChartsNatural Y N R' X E) (hA : CellHostCrossInputs Y N R' X E)
    (hT : CellTurnedModLaws hK hO hA (cellTurnedScale Y X)) :
    (I.data.premises rd hδ hX (I.data.readers rd hδ hX hw) (I.data.physVacua rd hδ hav hX hc₀)
      hcounts).TurnedBaseLaws :=
  I.turnedBaseLaws rd hδ hX (I.data.readers rd hδ hX hw) (I.data.physVacua rd hδ hav hX hc₀) hcounts hpD hpDv hc
    hNB hNC hA hT

end RNatCell

end Bent

/-! ### At the cell's own codes -/

open scoped Notation.NC Notation.NpC Notation.EbC Notation.hδC Notation.hcC Notation.lawsC Notation.WFPC Notation.KWC
  Notation.hFC Notation.PremC_3

/-- **The module laws of the base turned actions at the cell's own codes** (Lemma 15.17): in the
setting of `RNatBentTurnedBaseLaws`, whenever the crossed product of the host has its inputs, the base turned actions
are modules for it at the turned scale. -/
def RNatCellTurnedInputs : Prop :=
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)),
  (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
  ∀ (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
  ∀ hA : RNatCell.CellHostCrossInputs cell (NC) R' X (EbC),
    RNatCell.CellTurnedModLaws hK hO hA (RNatCell.cellTurnedScale cell X)) (BIX)

set_option maxHeartbeats 950000 in
/-- **The inputs of the crossed product of the host at the cell's own codes** (Lemma 15.16 and Section 15): the codes
are the comparison codes on their sub-codes (`RNatCell.cellHostCrossInputs_diag`), whose realizations are bridged. -/
theorem RNatCell.cellHostCrossInputs_ownCodes {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)} {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [inR : Nonempty pair.rightSupport]
    [inL : Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} (cell : RNatCell S C finite)
    {Lc : RNatSort → LeftOpenedCode S} (hLc : cell.OwnCodes Lc) (L : CrossLaws (cellCodes cell Lc))
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) : RNatCell.CellHostCrossInputs cell (NC) R' X E := by
  revert L
  obtain ⟨hper', Hg, Hz', comp, kc, Dd, hB, rfl⟩ := hLc
  intro L Cd R' X E
  have hbr : ∀ t, RNatCell.RealizedBridge cell (cell.sortRealized (cell.cellSorts Hg Hz' comp t) hper') := by
    intro t
    cases t with
    | grade => exact RNatCell.realizedBridge_of_sortBridge cell (cell.gradeSortBridge Hg) hper'
    | centre =>
      kernel_exact RNatCell.realizedBridge_of_sortBridge cell (cell.centreSortBridge (kcast% Hz')) hper'
    | comp j => kernel_exact hB j
  kernel_exact crossApp% (@RNatCell.cellHostCrossInputs_diag) q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C
    finite inR inL cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L Cd k' R' X E @hbr

open Lean Meta Elab Term in
/-- `inputsOf% h`: the inputs of the host of the cell that the type of `h` reads through `CellBentInputs.data`, taken
from that type as it stands, without elaborating them again. -/
local elab "inputsOf% " h:term:max : term => do
  let e ← elabTerm h none
  let ty ← instantiateMVars (← inferType e)
  let isData (x : Lean.Expr) : Bool := x.isAppOf ``SymPlGH.Evaluation.Odd.Record.RNatCell.CellBentInputs.data
  match ty.find? isData with
  | some x => return x.appArg!
  | none => throwErrorAt h "inputsOf%: the type does not read inputs of the host of the cell"

/-- **The turned base laws at the cell's own codes from the inputs of the crossed product and the module laws of the
base turned actions** (Lemma 15.17): the inputs of the crossed product hold at the
bridges of the cell's own codes (`RNatCell.cellHostCrossInputs_bridged`). -/
theorem rnatBentTurnedBaseLaws_of (h : RNatCellTurnedInputs) : RNatBentTurnedBaseLaws := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK
    hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀
  have hT := kapp% (@h) q P Rp D s C @hs finite roots pair inR inL S cell Lc L (@J) @hLc @hNc @hper Hz @hLz Cd
      k' R' X @hmem H HL LR @hHA @hcnt @hK @hO @hR @hE @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat
      @Rr @hw @hc₀
  suffices hA : RNatCell.CellHostCrossInputs cell (NC) R' X (EbC) by
    kernel_exact kappr% (@RNatCell.CellBentInputs.turnedBaseLaws_at) (inputsOf% hc) hc rd hδ hsupp hav hw hc₀
      (fun v b => kcast% (@rfl _ (RecordDatum.otwist (lawsC) ((RNatCell.bentCellOrbit cell (NC) R' X (EbC)).shift v)
        (RNatCell.bentPassD₀ cell (NC) R' X (EbC) hK hO b))))
      (fun v b => kcast% (@rfl _ (RecordDatum.otwist (lawsC) ((RNatCell.bentCellOrbit cell (NC) R' X (EbC)).shift v)
        (RNatCell.bentPassDv₀ cell (NC) R' X (EbC) hK hO b))))
      (fun v b => kcast% (@rfl _ (RecordDatum.otwist (lawsC) ((RNatCell.bentCellOrbit cell (NC) R' X (EbC)).shift v)
        (RNatCell.cellChartRec cell (NC) R' X (EbC) hK hO b))))
      hNB hNC hA (hT hA)
  kernel_exact crossApp% (@RNatCell.cellHostCrossInputs_ownCodes) q P Rp D s C finite pair inR inL S cell Lc hLc L Cd
    k' R' X (EbC)

end SymPlGH.Evaluation.Odd.Record
