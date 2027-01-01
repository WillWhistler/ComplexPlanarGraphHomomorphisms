module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnBlockMirrorDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockWordNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The per-block inputs of the mirror at the cell's own codes (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

At the cell's own codes (`RNatCell.OwnCodes`: the codes of the cell with the comparison codes on their sub-codes, the
comparison codes bridged), the identities of the blocks, the passages of the blocks through the wire letters and the
charts of the blocks are natural, the realized forms of the vacua are the nested caps cut by the vacuum projections,
and the vacuum projections are their own mates (`RNatCell.cellVacSelfMate_ownCodes` and its companions).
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

open scoped Notation.NC

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Lc : RNatSort → LeftOpenedCode S} (hLc : Y.OwnCodes Lc) (L : CrossLaws (cellCodes Y Lc))
  {Cd : (openedNewCodes (cellCodes Y Lc) L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes (cellCodes Y Lc) L).charged)
    (openedNewCodes (cellCodes Y Lc) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y Lc) L).points R')
      ((openedNewCodes (cellCodes Y Lc) L).readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y Lc) L).G
    (openedNewCodes (cellCodes Y Lc) L).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

include hLc

/-- **The identity of each block word is natural at the cell's own codes** (Lemma 15.16). -/
theorem cellNatural_blockId_ownCodes (b : Bool) : CellNatural Y (NC) R' X E (𝟙 (blockWord Y b)) := by
  obtain ⟨hp, Hg, Hz, comp, kc, Dd, hB, rfl⟩ := hLc
  exact Y.cellNatural_id_diag hp (Y.cellSorts Hg Hz comp) kc Dd L R' X E (codeBridge_cellSorts Y Hg Hz comp hp hB) _

/-- **The passages of the blocks through the wire letters are natural at the cell's own codes** (Lemma 15.16). -/
theorem cellNatural_blockPass_ownCodes (b x : Bool) : CellNatural Y (NC) R' X E (blockPassMap Y b x) := by
  obtain ⟨hp, Hg, Hz, comp, kc, Dd, hB, rfl⟩ := hLc
  exact Y.cellNatural_blockPass_diag hp (Y.cellSorts Hg Hz comp) kc Dd L R' X E
    (codeBridge_cellSorts Y Hg Hz comp hp hB) b x

/-- **The charts of the blocks are natural at the cell's own codes** (Lemmas 15.16 and 15.17). -/
theorem cellNatural_cellChart_ownCodes (b : Bool) : CellNatural Y (NC) R' X E (cellChart Y b) := by
  obtain ⟨hp, Hg, Hz, comp, kc, Dd, hB, rfl⟩ := hLc
  exact Y.cellNatural_diag_conjLift hp (Y.cellSorts Hg Hz comp) kc Dd L R' X E
    (codeBridge_cellSorts Y Hg Hz comp hp hB) (cellChart_actual Y b) (conjLift_cellChart Y b)

set_option maxHeartbeats 1000000 in
/-- **The realized form of each vacuum is the nested cap cut by its projection at the cell's own codes**
(Lemma 15.17). -/
theorem cellVacFormCap_ownCodes (b : Bool) :
    CellVacFormCap Y (NC) R' X E hK hO (X.adjoinWireDatum_snake R' E) b := by
  obtain ⟨hp, Hg, Hz, comp, kc, Dd, hB, rfl⟩ := hLc
  exact Y.cellVacFormCap_diag hp (Y.cellSorts Hg Hz comp) kc Dd L R' X E (codeBridge_cellSorts Y Hg Hz comp hp hB)
    hK hO b

set_option maxHeartbeats 1000000 in
/-- **The realized vacuum projection of each block is its own mate at the cell's own codes** (Lemma 15.17). -/
theorem cellVacSelfMate_ownCodes (b : Bool) :
    CellVacSelfMate Y (NC) R' X E hK hO (X.adjoinWireDatum_snake R' E) b := by
  obtain ⟨hp, Hg, Hz, comp, kc, Dd, hB, rfl⟩ := hLc
  exact Y.cellVacSelfMate_diag hp (Y.cellSorts Hg Hz comp) kc Dd L R' X E (codeBridge_cellSorts Y Hg Hz comp hp hB)
    hK hO b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
