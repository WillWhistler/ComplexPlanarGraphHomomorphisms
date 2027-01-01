module

public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandNaturalsOwn
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.LandApp
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentRootLand
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandRootPair
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCopiedPinPosition
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Record.LegsX.LegReaderAction
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsOwn
public import SymPlGH.Evaluation.Odd.Record.AvailableRootBelow
public import SymPlGH.Evaluation.Odd.Record.PinPositionSelect
public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot
public import SymPlGH.Evaluation.Odd.Record.ChargedAvailableRoot
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandRootResidue
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRootPlaceCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandColumnReadings
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceChart
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The data of the pieces at the root cuts from their residue (Lemmas 13.27 and 15.17)

Lemmas 13.27 and 15.17.

`RNatBentRootLandCore`: in the setting of `RNatBentRootLandData`, at every pair `c*` below the root and every live
slot piece of every root cut, the residue of its data (`RNatCell.RootLandPieceResidue`) for the slices `root⁻¹ B` of
the host action of the centre on the head letter. `rnatBentRootLandData_of_core` gives `RNatBentRootLandData`: the
factors are isometries (`cellPieceA_isometry`, `cellPieceB_isometry`); the cut of the piece is `K D^Z_x` at the moved
slot `x` (`_hHZ`), the reader is its reading along the matching (`unitValC_refinedReader_slot`), the slices of the host
action are `B_c ⊗ 1` along the matching (`placeSlice_centreHostAction`, `slotWordEquiv_wireSplitG`,
`kronecker_one_submatrix_prod`), and at the block `x` the pinned place cut is the reading of `D^Z_x`
(`cellBent_pinnedPlaceCut_moved`, the slot moved back and forward by the shift: `sortLabels_shift_apply`), so it fixes
the reader (`fix_reader_of_refined`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

variable {L₀ : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L₀}

/-- A slot moved back by a permutation and forward again is itself. -/
theorem sortLabels_shift_apply (zs : R₀.sorts) (g : R₀.Perms) (k : Fin (R₀.slots zs)) :
    g zs ((sortLabels (R := R₀) zs).act g⁻¹ k) = k := by
  show g zs ((g⁻¹) zs k) = k
  rw [Pi.inv_apply]
  exact Equiv.apply_symm_apply (g zs) k

end RecordDatum

/-- **A place cut fixes the reader of a refined piece** (Lemma 15.17): for `Θ = (K D Λ)` read along `f`, `K`, `D`
commuting idempotents, a matrix that is the reading of `D` fixes `Θ`. -/
theorem fix_reader_of_refined {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (f : J ≃ I)
    (Kc Dz Λ : Matrix I I ℂ) (Θ Dp : Matrix J J ℂ) (hΘ : Θ = (Kc * Dz * Λ).submatrix f f) (hKK : Kc * Kc = Kc)
    (hDz : Dz * Dz = Dz) (hc : Kc * Dz = Dz * Kc) (hsub : Dp = Dz.submatrix f f) : Dp * Θ = Θ := by
  obtain ⟨hDD, hDK, hΘ'⟩ := refinedCopy_premises f Kc Dz Λ hKK hDz hc
  rw [← hsub] at hDD hDK hΘ'
  rw [hΘ]
  exact placeCut_fix_reader (Kc.submatrix f f) _ _ hDD hDK hΘ'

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

open scoped Notation.NC Notation.NpC Notation.EbC Notation.E0C Notation.lawsC Notation.KWC Notation.FIC Notation.hFC
  Notation.eC Notation.HostC

set_option maxHeartbeats 8000000 in
/-- **The residue of the data of the live slot pieces at the root cuts** (Lemma 15.17): in the setting of
`RNatBentRootLandData`, `RNatCell.RootLandPieceResidue` at the vacuum `c*` for the slices `root⁻¹ B` of the host
action of the centre. -/
stmt_def RNatBentRootLandCore : Prop :=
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
  ∀ cs : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
    X.complexData.prod X.h ((NC).copiedPointPattern R' cs.1 cs.2) = X.h →
    ∃ (sJ : Fin ((FIC).datum.slotMatePieces) → Bool ⊕ (NC).τ)
      (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))),
      ∀ c₀, ((RecordDatum.WireCell.lifts (BIC).data.cw).scalarLetterAlgebra
          (RecordDatum.WireCell.lifts_laws (BIC).data.laws) (Set.range RecordDatum.wemb)).IsReadingAtom c₀ →
        ∀ (b : Fin (FIC).datum.letters) (j : Fin ((FIC).datum.readerCount b)),
          (BIC).data.LiveCut (eC) ((FIC).datum.smPieceAt b (some j)) →
          ∀ hw : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostC).obj,
          kapp% (RNatCell.RootLandPieceResidue cell (NpC) R' X (EbC))
              hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
            RNatSort.centre hZ (hFC) Rr (eC)
            ((BIC).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
            ((BIC).data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
            (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) cs rfl
            (fun h => (X.L.complexEmbedding (RNatCell.cellBlockRoot cell X))⁻¹ •
                (openedVec (K := (NC).family.code (Sum.inr RNatSort.centre)) ((cellCodes cell Lc) RNatSort.centre).emb
                  (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
                    ((RNatCell.zWordCode cell).a / (hadamardClassScale
                      (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
                        chartUnitScale (Fin q) pair.leftSupport))
                    (RNatCell.zWordCode cell).eOf b)
                  (cast (RNatCell.centreH_eq cell (NC) (RNatCell.zWordCode cell) RNatSort.centre hZ).symm h)).submatrix
                  Prod.fst Prod.fst)

open Lean Meta Elab Term in
/-- `residue_args% h`: for `h` a residue of the data at a root cut (`RNatCell.RootLandPieceResidue …`), the data lemma
applied to the arguments of that residue, read off the type of `h`. -/
local elab "residue_args% " r:ident : term => do
  let h ← elabTerm r none
  let t := (← instantiateMVars (← inferType h)).consumeMData
  unless t.isAppOf ``RNatCell.RootLandPieceResidue do throwError "expected residue, got {t.getAppFn.constName?}"
  let f := Lean.mkConst ``RNatCell.rootLandPieceData_of_residue t.getAppFn.constLevels!
  let ty ← instantiateForall (← inferType f) t.getAppArgs
  let .forallE `hNB _ _ _ := ty.consumeMData | throwError "residue parameter mismatch {ty.consumeMData.bindingName!}"
  return mkAppN f t.getAppArgs

end SymPlGH.Evaluation.Odd.Record
