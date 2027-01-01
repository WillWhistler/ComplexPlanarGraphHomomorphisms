module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodesFull
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag

/-!
# The codes of a cell with the comparison codes on their sub-codes are on their whole spaces (Lemma 15.17)

See Lemma 15.17.

The codes of a cell at the sorts, with the comparison codes on their pin-summed sub-codes (`sortsLeftD`), are the
compressions of their word codes to their ranges and of the sub-codes to theirs, whose projections are the identity
(`cellCodes_P_oneD`); so the family of the new codes of such a cell is on whole spaces (`cellCodes_family_PD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The codes of a cell with the comparison codes on their sub-codes are on their whole spaces**: each is the
compression of its word code, or of the sub-code, to its range. -/
theorem cellCodes_P_oneD (cell : RNatCell S C finite) (hper : 2 < period) (sc : RNatSort → RNatCell.CellSortCode cell)
    (kc : Fin 2 → ℕ) (Dd : ∀ j, RNatCell.CellDiagData cell (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
    (t : RNatSort) : (cellCodes cell (cell.sortsLeftD hper sc kc Dd) t).code.P = 1 := by
  cases t <;> rfl

end SymPlGH.Evaluation.Odd.Record
