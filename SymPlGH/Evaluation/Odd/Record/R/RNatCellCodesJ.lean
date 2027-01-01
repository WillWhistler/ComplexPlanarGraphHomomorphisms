module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSelfPass
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag

/-!
# The codes of the cell with the comparison codes on the cut range (Lemma 15.17)

See Section 15.

* `RNatCell.CutComp`: comparison codes that are the comparison code on the cut range at some of its laws whose
  carried product is fixed by the crossing of the lift word;
* `RNatCell.OwnCodesJ`: codes at the sorts that are the codes of the cell with such comparison codes, on their
  pin-summed sub-codes;
* `RNatCell.OwnCodesJ.to_own_codes`: such codes are codes of the cell (`RNatCell.OwnCodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **Comparison codes on the cut range** (Lemma 15.17): both comparison codes are the comparison code on the cut
range `J = (D ⊗ D) J′` at an end-cut map of the host letter and laws of the code on the cut range, the end cut natural
for the passages of the wires, the scale of the product the value of a nonzero element of the field, and the crossing
of the lift word fixing the carried product. -/
def RNatCell.CutComp (cell : RNatCell S C finite) (comp : Fin 2 → RNatCell.CellSortCode cell) : Prop :=
  ∃ (Dm : _ ⟶ _) (n : ℕ) (h : cell.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = cell.jScale n)
    (hE : cell.JCutWireNat Dm), cell.JCutLiftComm Dm n h hs hE ∧ comp = fun _ => cell.jCutSortCodeOld Dm n h hs hE

/-- **Codes at the sorts that are the codes of the cell with the comparison codes on the cut range**
(Lemma 15.17): at a period above `2`, the grade code, the code of the centre and two bridged comparison codes on
the cut range, given at their left letters, the comparison codes on their pin-summed sub-codes (`sortsLeftD`). -/
abbrev RNatCell.OwnCodesJ (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) : Prop :=
  ∃ (hper : 2 < period) (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
    (Hz : RNatCell.CentreLetterData cell) (comp : Fin 2 → RNatCell.CellSortCode cell) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j)),
    (∀ j, cell.SortBridged (comp j) hper) ∧ cell.CutComp comp ∧
      Lc = cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd

/-- **Codes of the cell with the comparison codes on the cut range are codes of the cell.** -/
theorem RNatCell.OwnCodesJ.to_own_codes {cell : RNatCell S C finite} {Lc : RNatSort → LeftOpenedCode S}
    (h : cell.OwnCodesJ Lc) : cell.OwnCodes Lc := by
  obtain ⟨hper, Hg, Hz, comp, kc, Dd, hB, -, rfl⟩ := h
  exact ⟨hper, Hg, Hz, comp, kc, Dd, hB, rfl⟩

end SymPlGH.Evaluation.Odd.Record
