module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeInputsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHostMaps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized identities of the block words are natural at the cell's own codes (Lemma 15.17)

Lemma 15.17.

At codes that are the codes of the cell (`RNatCell.OwnCodes`), the realizations of the codes are bridged
(`gradeSortBridge`, `centreSortBridge`, the comparison codes bridged), so the realized identity of every word is natural for the passages of the extra words
(`cellNatural_id_bridged`). In particular the realized identity of a block word of the host is natural
(`RNatCell.cellNatural_blockWord_own`), and the realized projection `cellBlockE b` of a block word is an opened bimodule
map (`RNatCell.obimod_cellBlockE_own`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

section Bridges

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option maxHeartbeats 600000 in
/-- The realizations of the codes of the cell are bridged at every sort (Lemma 15.17): the grade code and the code of
the centre by their bridges, the comparison codes by hypothesis. -/
theorem codeBridge_cellSorts (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : CentreLetterData Y)
    (comp : Fin 2 → CellSortCode Y) (hper : 2 < period) (hB : ∀ j, Y.SortBridged (comp j) hper) :
    ∀ t, CodeBridge Y (Y.cellSorts Hg Hz comp) hper t
  | .grade => realizedBridge_of_sortBridge Y (Y.gradeSortBridge Hg) hper
  | .centre => realizedBridge_of_sortBridge Y (Y.centreSortBridge Hz) hper
  | .comp j => hB j

end Bridges

end RNatCell

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Lc : RNatSort → LeftOpenedCode S} (hLc : Y.OwnCodes Lc) (L : CrossLaws (cellCodes Y Lc))
  {Cd : (openedNewCodes (cellCodes Y Lc) L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y Lc) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes (cellCodes Y Lc) L).charged)
    (openedNewCodes (cellCodes Y Lc) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.LObjY Notation.AlphY Notation.EActY

include hLc in
set_option maxHeartbeats 340000 in
/-- **The realized identity of a block word is natural at the cell's own codes** (Lemma 15.17): from the bridges of
the codes of the cell. -/
theorem cellNatural_blockWord_own (b : Bool) :
    CellNatural Y (openedNewCodes (cellCodes Y Lc) L) R' X E (𝟙 (blockWord Y b)) := by
  obtain ⟨hp, Hg, Hz, comp, kc, Dd, hB, rfl⟩ := hLc
  have hbr := codeBridge_cellSorts Y Hg Hz comp hp hB
  exact Y.cellNatural_diag_of_squares hp (Y.cellSorts Hg Hz comp) kc Dd L R' X E ((EActY).id_mem _) fun t =>
    kPair_cutCab_square_idem Y (Y.sortRealized (Y.cellSorts Hg Hz comp t) hp)
      (listPassive S ((AlphY).rword (blockWord Y b)))
      (Y.realizeWire_act ((EActY).id_mem _)) (realizeWire_idem Y (Category.comp_id (𝟙 (blockWord Y b))))
      (realize_wholeBank_of_act Y (Y.realizeWire_act ((EActY).id_mem _))) _ (listCable_hom_wire _ _)
      (treeCable_word _ _ (fun _ => rfl) _ rfl) (hbr t _ _)

include hLc in
/-- **The realized projection of a block word is an opened bimodule map at the cell's own codes** (Lemma 15.17). -/
theorem obimod_cellBlockE_own
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y Lc) L).G
      (openedNewCodes (cellCodes Y Lc) L).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι) (b : Bool) :
    (X.adjoinWireDatum E false).OBimod (X.adjoinWireDatum_laws E false)
      (cellBlockE Y (openedNewCodes (cellCodes Y Lc) L) R' X E hK hO b) :=
  obimod_realNat Y (openedNewCodes (cellCodes Y Lc) L) R' X E hK hO _
    (cellNatural_blockWord_own Y hLc L R' X E b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
