module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentInputsBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceVacuum
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Util.CtorTerms
public import SymPlGH.Util.KernelTerms

/-!
# The inputs of the host of the cell at the cell's own codes, with the passages of its blocks

Lemmas 15.16, 15.17 and 15.19.

The inputs of the host of the cell at a record frame of the cell's own codes (`RNatCell.CellBentInputs`) are built in
one form, the notation `BIC` of the scope `BentInputs`: the naturality of the passages and structure maps of the uncut
host, the code of the centre at its sort, the facts of its copies, the double crossing of the host, the passage of the
copies through the wire letters, and the block data of the host (`RNatCell.cellBentInputsBP`) with its bimodule law,
its passage by every vacuum and its physical realization at the bend frame. The block data rest on three naturality
statements of the cell:
* `RNatCell.BlockPassesNatural`: the passages of the blocks through the letters of the wire are natural;
* `RNatCell.ChartsNatural`: the charts of the blocks into the middle pair are natural;
* `RNatCell.ChartTwistsNatural`: the base cable of the uncut host is natural for the slot twists of the realized
  charts.
`RNatCell.cellBentInputsBP_obimodN`, `cellBentInputsBP_passesN` and `cellBentInputsBP_physN` give the three fields from
them.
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
open SymPlGH.Evaluation.Odd.Fine (corner_one one_mem_refAlg')

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.HostY Notation.KW Notation.PW Notation.RL

/-- **The passages of the blocks through the letters of the wire are natural** (Lemma 15.16). -/
def BlockPassesNatural : Prop :=
  ∀ b x, CellNatural Y N R' X E (blockPassMap Y b x)

/-- **The charts of the blocks into the middle pair are natural** (Lemma 15.17). -/
def ChartsNatural : Prop :=
  ∀ b, CellNatural Y N R' X E (cellChart Y b)

/-- **The base cable of the uncut host is natural for the slot twists of the realized charts of the blocks**
(Lemma 15.16). -/
def ChartTwistsNatural (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) : Prop :=
  ∀ (b : Bool) (k : (X.adjoinWireDatum E false).Perms), RecordDatum.CabNat (laws := RL)
    (h := (⟨cellHostWord Y N R' X E (HostY).obj⟩ : RecordDatum.WordCat (RL)))
    (RecordDatum.wordRd (RL) (cellHostE Y N R' X E hK hO (KW)))
    (fun c => RecordDatum.wordRd (RL) (cellWirePass₀ Y N R' X E hK hO (KW) (PW) (cellSrcUL Y X) c))
    (RecordDatum.wordRd (RL) (RecordDatum.otwist (RL) k (cellChartRec Y N R' X E hK hO b)))

variable {Y N R' X E} (Np : N.Placement) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X E (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X E (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X E (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

/-- **The block data are bimodule maps** (the field `hbp` of `CellBentInputs`) from the naturality of the passages and
charts of the blocks. -/
theorem cellBentInputsBP_obimodN (hNB : BlockPassesNatural Y N R' X E) (hNC : ChartsNatural Y N R' X E) :
    (cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest).Obimod :=
  cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC

/-- **Every vacuum passes the block data** (the field `hbpw` of `CellBentInputs`, Lemma 15.16). -/
theorem cellBentInputsBP_passesN (hNB : BlockPassesNatural Y N R' X E) (hNC : ChartsNatural Y N R' X E)
    (hnat : ChartTwistsNatural Y N R' X E hK hO) (w : (bentCellOrbit Y N R' X E).V) :
    (cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest).Passes w :=
  cellBentInputsBP_passes Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC hnat w

include rd hδ in
/-- **The block data are realized physically with their adjoints at the physical frame of the bend datum** (the field
`hbp_p` of `CellBentInputs`, Lemmas 15.17 and 15.19). -/
theorem cellBentInputsBP_physN
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) (hNB : BlockPassesNatural Y N R' X E) (hNC : ChartsNatural Y N R' X E) :
    (cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest).Phys
      (Np.bendWirePhysFrame R' Y.xfer Y.roots C Y.conj Y.keep X E false) :=
  cellBentInputsBP_phys Y Np R' X E rd hδ hK hO hN hper hNe hNm hNu zs hZ hF rest hav hX hNB hNC

end RNatCell

end Bent

namespace BentInputs

set_option hygiene false in
/-- The inputs of the host of the cell at a record frame of the cell's own codes, at the refined readers of head cuts of
the readers of the action of the comparison codes, with the block data of the host; the fields are elaborated alone
and checked by the kernel. -/
scoped notation "BIC" => (kctor% (RNatCell.CellBentInputs cell (cellPlacement cell (cellCodes cell Lc) L) R' X
    (H.refinedExtended HL LR) hK hO)
  hN
  (lt_trans one_lt_two hper)
  hNe
  hNm
  hNu
  RNatSort.centre
  hZ
  (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell Lc) L) R'
    X (H.refinedExtended HL LR) hK hE hR hO
    (zs := RNatSort.centre) (hZ := hZ))
  Rr.hcd
  Rr.hQs
  (RNatCell.host_wireSymm_all cell (openedNewCodes (cellCodes cell Lc) L) R' X
    (H.refinedExtended HL LR) (RNatCell.wholeHostCode cell)
    (RNatCell.hostLetterPassesWhole cell)
    (RNatCell.host_twoPairSymm cell (RNatCell.wholeHostCode cell) (RNatCell.hostLetterPassesWhole cell) hcore))
  ((kapp% (RNatCell.cellWirePass₀_whole_centreCopy cell Lc L R' RNatSort.centre hZ X
    (H.refinedExtended HL LR) hK hO (RNatCell.cellSrcUL cell X)
    hper) Hz) hLz
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell Lc) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ))
    (RNatCell.cellBlockRoot cell X)
    (fun i => X.unbend_obimod (H.refinedExtended HL LR) false
      (Rr.hcd i).obimod_c))
  (RNatCell.cellBentInputsBP cell (cellPlacement cell (cellCodes cell Lc) L) R' X
    (H.refinedExtended HL LR) hK hO hN (lt_trans one_lt_two hper)
    hNe hNm hNu RNatSort.centre hZ
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell Lc) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ)) Rr)
  (RNatCell.cellBentInputsBP_obimodN (cellPlacement cell (cellCodes cell Lc) L) hK hO hN (lt_trans one_lt_two hper)
    hNe hNm hNu RNatSort.centre hZ
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell Lc) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ)) Rr hNB hNC)
  (RNatCell.cellBentInputsBP_passesN (cellPlacement cell (cellCodes cell Lc) L) hK hO hN (lt_trans one_lt_two hper)
    hNe hNm hNu RNatSort.centre hZ
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell Lc) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ)) Rr hNB hNC hnat)
  (RNatCell.cellBentInputsBP_physN (cellPlacement cell (cellCodes cell Lc) L)
    (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg)
    ((cellPlacement cell (cellCodes cell Lc) L).refinedReadersActual cell.xfer cell.roots C cell.conj cell.keep R' X
      (J R').1.toOpenedCompReaders hmem ((J R').2.1 X) (RNatCell.cellPlacement_jActualAdj cell _ L _) hHA rfl)
    hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell Lc) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ)) Rr hav hsupp hNB hNC)
  (RNatCell.HeadsAtOpened.vSel cell H HL LR))

end BentInputs

end SymPlGH.Evaluation.Odd.Record
