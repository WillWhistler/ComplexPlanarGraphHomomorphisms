module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyField
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodesJ

/-!
# The cell's own codes with the entries of their sub-codes in a field (Section 15)

See Section 15.

`RNatCell.OwnDiagIn`: the left letters `Lc` are the codes of the cell at the sorts with the comparison codes on
bridged sub-codes (`RNatCell.sortsLeftD`), and the entries of these sub-codes, of their isometries and of the slot
embeddings of the coordinates `Cd` (`RNatCell.diagEntries`) lie in the field `K`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

set_option maxHeartbeats 400000 in
/-- **The cell's own codes with the entries of their sub-codes in a field** (Section 15): the left
letters are the codes of the cell at the sorts with the comparison codes on bridged sub-codes, and the entries of
the sub-codes, of their isometries and of the slot embeddings of the coordinates lie in the field. -/
def RNatCell.OwnDiagIn (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) {σ : Type} [Fintype σ]
    [DecidableEq σ] {F : FrobCodeFamily σ} (Cd : F.Coords) (K : ExactFieldPresentation) : Prop :=
  ∃ (hper' : 2 < period) (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
    (Hz' : RNatCell.CentreLetterData cell) (comp : Fin 2 → RNatCell.CellSortCode cell) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j)),
    (∀ j, cell.SortBridged (comp j) hper') ∧ Lc = cell.sortsLeftD hper' (cell.cellSorts Hg Hz' comp) kc Dd ∧
    ∀ z ∈ RNatCell.diagEntries Cd (cell.cellSorts Hg Hz' comp) kc Dd, z ∈ K.complexEmbedding.range

end SymPlGH.Evaluation.Odd.Record
