module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLegCommOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedModLawsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned base laws of the host of the cell at the cell's own codes (Lemma 15.17)

Lemmas 15.16 and 15.17 and Section 15.

`RNatCell.cellTurnedModLaws_own`: at the cell's own codes, for every extended reader, the crossed product of the
host has its inputs (`RNatCell.cellHostCrossInputs_diag`) and the base turned actions are modules for it at the turned
scale (`RNatCell.cellTurnedModLaws_of`), when the passages and the charts of the blocks are natural. The strand passes
through the vacua, the vacuum identities and the vacuum products are natural at the bridges of the cell's own codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.NC

set_option maxHeartbeats 1200000 in
/-- **The turned base laws of the host of the cell at the cell's own codes** (Lemmas 15.16 and 15.17 and Section 15):
the crossed product of the host has its inputs, and the base turned actions are modules for it
at the turned scale, when the passages and the charts of the blocks are natural. -/
theorem cellTurnedModLaws_own {Lc : RNatSort → LeftOpenedCode S} (hLc : Y.OwnCodes Lc)
    (L : CrossLaws (cellCodes Y Lc)) {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (E : X.ExtendedReaders) (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) (hNB : BlockPassesNatural Y (NC) R' X E) (hNC : ChartsNatural Y (NC) R' X E) :
    ∃ hA : CellHostCrossInputs Y (NC) R' X E, CellTurnedModLaws hK hO hA (cellTurnedScale Y X) := by
  obtain ⟨hper', Hg, Hz', comp, kc, Dd, hB, rfl⟩ := hLc
  have hbr := realizedBridge_cellSorts Y hper' Hg Hz' comp hB
  have hA := cellHostCrossInputs_diag Y hper' (Y.cellSorts Hg Hz' comp) kc Dd L R' X E hbr
  exact ⟨hA, cellTurnedModLaws_of hK hO hA (cupWire_actual Y) (X.adjoinWireDatum_pivotalBends' _ false)
    (fun b => Y.cellNatural_strandId_diag hper' (Y.cellSorts Hg Hz' comp) kc Dd L R' X _ hbr b)
    (fun x b => Y.cellNatural_strandPass_block_diag hper' (Y.cellSorts Hg Hz' comp) kc Dd L R' X _ hbr x b) hNB hNC
    (fun b => Y.cellNatural_vacMul_diag hper' (Y.cellSorts Hg Hz' comp) kc Dd L R' X _ hbr b)⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
