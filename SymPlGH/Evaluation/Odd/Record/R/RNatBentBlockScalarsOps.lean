module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockScalarsOps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlacePositionsOf
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentBlockScalars
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The block scalars at the cell's own codes from the operators of the cut copies (Lemma 15.17)

Lemma 15.17 (the diagonal at the common reference: `κ(j_i ⊗ x) = x p_i`,
the right action of the vacuum block through the host product), Lemma 15.16.

`rnatBentBlockScalars_of_ops`: **`RNatBentBlockScalars` from the operator data of the live slot pieces**
(`RNatBentCopyMemberOps`: vacua at each slot and atom, sorts and slots of the places, and at every atom and live slot
piece the operators of the elements of the cut units acting on the copies of the range of the piece by scalars, as
idempotent, orthogonal and complete families there, `RNatCell.CopyMemberOps`), through
`RNatCell.cellBentInputs_blockScalars_of_ops`.
`rnatBentTurnedMirrors_of_star`: **`RNatBentTurnedMirrors` from the star of the elements of the cut units**
(`RNatBentTurnedStar`, `RNatCell.cellBentInputs_turnedMirrors_of_star`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker


open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.FIC Notation.hFC

set_option maxHeartbeats 6400000
/-- **The operator data of the live slot pieces at the cell's own codes** (Lemma 15.17): in the setting of
`RNatBentFrameRest`, at the vacuum `CellBentData.vsel` of each slot and atom, a sort and a slot at each piece, and at
every atom of the scalars
passing the embedded letters and every live slot piece the operator data of the piece at its vacuum
(`RNatCell.CopyMemberOps`). -/
def RNatBentCopyMemberOps : Prop :=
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)),
  ∃ (sJ : Fin ((FIC).datum.slotMatePieces) →
      Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))),
    ∀ c₀, ((RecordDatum.WireCell.lifts (BIC).data.cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws (BIC).data.laws) (Set.range RecordDatum.wemb)).IsReadingAtom c₀ →
      ∀ (b : Fin (FIC).datum.letters)
        (j : Fin ((FIC).datum.readerCount b)),
        RecordDatum.ocut (X.bendWireDatum (EbC) false) c₀
            ((BIC).data.rdW ((FIC).datum.smPieceAt b (some j))) ≠
          0 →
        RNatCell.CopyMemberOps cell (NpC) R' X (EbC) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
          RNatSort.centre hZ (hFC) Rr c₀
          ((BIC).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
          ((BIC).data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
          (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j)))
          ((BIC).data.vsel c₀ ((FIC).datum.slotOfPiece
            ((FIC).datum.smPieceAt b (some j)))) rfl

set_option maxHeartbeats 200000

/-- **The elements of the cut units at the cell's own codes are fixed by the star** (Lemmas 15.17 and 15.23): in the
setting of `RNatBentFrameRest`, `RNatCell.CellTurnedStar`. -/
def RNatBentTurnedStar : Prop :=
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
    (_hHA : cell.HeadsAtOpened rfl R' X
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
  RNatCell.CellTurnedStar cell (NpC) R' X (EbC) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre
      hZ (hFC) Rr

set_option maxHeartbeats 1000000 in
/-- **`RNatBentTurnedMirrors` from the star of the elements of the cut units** (Lemmas 15.17 and 15.23). -/
theorem rnatBentTurnedMirrors_of_star (hst : RNatBentTurnedStar) : RNatBentTurnedMirrors := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc
  have hLc₀ := hLc
  cases hLc with | intro hper' hcs10 =>
  cases hcs10 with | intro Hg hcs11 =>
  cases hcs11 with | intro Hz' hcs12 =>
  cases hcs12 with | intro comp hcs13 =>
  cases hcs13 with | intro kc hcs14 =>
  cases hcs14 with | intro Dd hcs15 =>
  cases hcs15 with | intro hB hce16 =>
  subst hce16
  let Lc := cell.sortsLeftD hper' (cell.cellSorts Hg Hz' comp) kc Dd
  have hbr : ∀ t, RNatCell.RealizedBridge cell (cell.sortRealized (cell.cellSorts Hg Hz' comp t) hper') := by
    intro t
    cases t with
    | grade => kernel_exact RNatCell.realizedBridge_of_sortBridge cell (cell.gradeSortBridge Hg) hper'
    | centre => kernel_exact RNatCell.realizedBridge_of_sortBridge cell (cell.centreSortBridge (kcast% Hz')) hper'
    | comp j => kernel_exact hB j
  intro hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat
    Rr
  have hS := kapp% (@hst) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc₀ hNc hper Hz hLz Cd k' R' X
    hmem H HL LR hHA hcnt hK hO hR hE hav
    hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr
  bix_def B
  kernel_exact crossApp% (@RNatCell.cellBentInputs_turnedMirrors_of_star) q P Rp D (2 ^ s)
    (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell (NC) (NpC) Cd k' R' X (EbC) hK hO hN
    (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ (hFC) Rr (RNatCell.HeadsAtOpened.vSel cell H HL LR)
    B.hsym B.hcpass B.hbp B.hbpw B.hbp_p hNB hNC
    (fun b => RNatCell.cellNatural_strandId_diag cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L R' X (EbC) hbr b)
    (fun x b => RNatCell.cellNatural_strandPass_block_diag cell hper' (cell.cellSorts Hg Hz' comp) kc Dd L R' X (EbC)
      hbr x b) hS

end SymPlGH.Evaluation.Odd.Record
