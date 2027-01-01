module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2StrandListCuts
public import SymPlGH.Paper.Section15CutsTestC2Laws
public import SymPlGH.Paper.Section15CutsTestCutStrandCarried
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortBridgeTestD
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut of the lists of codes for the test of a side (Section 15.12, clause (T0) at the cell)

Lemmas 15.16 and 15.17, clause (T0) of Theorem 15.20.

* `testCutStrand_listCuts_of_cross`: **the cut of the lists of codes for the test of a side** at the codes of the cell
  with the comparison codes on their sub-codes (the input `HL` of `testCutStrandC2SL_of_listCuts`), from the
  comparison at independent positions of the host cables of the codes through the word of the test with the
  transported passage of the carried square of the probe.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.AlphY

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.NYD Notation.WuS

set_option hygiene false in
local notation "EmD[" t "]" => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb

set_option hygiene false in
local notation "QB" => fun t => Y.sortsOwnPassD hper sc kc Dd L (Y.testCutStrand b).obj t

variable {Cd : (NYD).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NYD).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NYD).charged) (NYD).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

include R' X E in
set_option maxHeartbeats 1600000 in
/-- **The cut of the lists of codes for the test of a side** (clause (T0) of Theorem 15.20; Lemmas 15.16 and 15.17),
at the codes of the cell with the comparison codes on their sub-codes: the laws of the test as a cut strand at the
position pair of the cell (`testCutStrand_copyAdjLaws`), its carried strand through tensors of words as a cable
(`copyTestPass_copyTensor`), the host cables of the codes through the word of the test with their pin readings,
bridges and step merges (`sortsHostA`, `sortsPinA`, `sortsD_bridgeA`, `sortsD_mergeReadA`), and the comparison at
independent positions of the host cables with the transported passage of the carried square of the probe (`hC`). -/
theorem testCutStrand_listCuts_of_cross (b : Bool)
    (hC : StrandCrossCompare Y (NYD) (fun t => (sc t).U) (Y.testCutStrand b).copyObj
      (Y.testCutStrand b).copyCoords (Y.testCutStrand b).copyPass (Y.copyTestCut b)
      (fun t d => strandSortsHostAt Y (Y.sortsHostA sc (Y.testCutStrand b).obj t) d)
      (fun t d => strandSortsCodeAt Y sc (A := (Y.testCutStrand b).obj) t d)) :
    StrandListCuts Y (NYD) (fun t => (sc t).U) (Y.sortsCoordsD hper sc kc Dd) (fun t => EmD[t])
      (Y.testCutStrand b).obj (Y.testCutStrand b).cut (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyCoords
      (Y.copyTestAdj b) (QB) := by
  kernel_exact kapp% @cutStrandListCuts_sortsD_of_cross q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y hper sc kc Dd L Cd k' R' pts rdr X E (Y.testCutStrand b) (Y.copyTestCut b) (Y.copyTestAdj b)
    (Y.testCutStrand_copyAdjLaws b) (Y.testCutStrand_copyPass_unit b) (Y.copyTestPass_copyTensor b)
    (fun t => Y.sortsHostA sc (Y.testCutStrand b).obj t) (fun t => Y.sortsPinA sc (Y.testCutStrand b).obj t)
    (fun t => Y.sortsD_bridgeA hper sc kc Dd L (Y.testCutStrand b).obj t)
    (fun t => Y.sortsD_mergeReadA sc (Y.testCutStrand b).obj t) hC

end RNatCell

end SymPlGH.Evaluation.Odd.Record
