module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPassWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSymmHost
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockRoot
public import SymPlGH.Util.InlineProofs

/-!
# The inputs of the host of the cell at the cell's own codes as one constant

Lemmas 15.16 and 15.17.

`RNatCell.bentInputsOf` is the inputs `BIC` of the host of the cell (`RNatCell.CellBentInputs`) at a record frame of
the cell's own codes, as a constant of the hypotheses they are built from. A statement that reads the fields of the
inputs states them at `bentInputsOf` applied to its hypotheses (the notation `BIX` of the scope `BentInputs`): the
fields are then projections of one constant, and the inputs are elaborated once, here.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.OrderedCoordinateMatrix

set_option hygiene false in
local notation "NC" => openedNewCodes (cellCodes cell Lc) L

set_option hygiene false in
local notation "NpC" => cellPlacement cell (cellCodes cell Lc) L

set_option hygiene false in
local notation "EbC" => H.refinedExtended HL LR

set_option hygiene false in
local notation "lawsC" => X.bendWireDatum_laws (EbC) false

set_option hygiene false in
local notation "WFPC" => (NpC).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EbC) false

set_option hygiene false in
local notation "KWC" => RNatCell.wholeHostCode cell

set_option hygiene false in
local notation "hFC" => RNatCell.centreCopyField_zWord (NC) R' X (EbC) hK hE hR hO (zs := RNatSort.centre) (hZ := hZ)

with_proofs_inline
set_option maxHeartbeats 6400000 in
/-- **The inputs of the host of the cell at the cell's own codes, as one constant**
(Lemmas 15.16 and 15.17): the inputs `BIC` at a record frame of the cell's own codes, at the refined readers of the head
cuts, from the naturality facts of the host and the rest of the bent cell. -/
def RNatCell.bentInputsOf {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    {C : FramedCyclicPresentation D (2 ^ s)} {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    (Cd : (NC).family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)) :
    RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO :=
  BIC

namespace BentInputs

set_option hygiene false in
/-- The inputs of the host of the cell at the hypotheses of a statement in the setting of `RNatBentFrameRest`, as
`RNatCell.bentInputsOf` applied to them: the fields of the inputs are then projections of one constant. -/
scoped notation "BIX" => (RNatCell.bentInputsOf cell Lc L J hper Hz hLz Cd k' R' X hmem H HL LR hHA hK hO hR hE hav
  hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr)

end BentInputs

end SymPlGH.Evaluation.Odd.Record
