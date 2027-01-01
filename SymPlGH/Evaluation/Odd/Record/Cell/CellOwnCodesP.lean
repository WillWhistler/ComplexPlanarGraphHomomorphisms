module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodesFull
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes

/-!
# The codes of the opened family at the cell's own codes are on their whole spaces (Lemma 15.17)

See Lemma 15.17.

At the cell's own codes (`RNatCell.OwnCodes`) the codes at the sorts are those of the cell given at their left letters,
so the codes of the opened family are on their whole spaces (`RNatCell.OwnCodes.family_P`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes

/-- **The codes of the opened family at the cell's own codes are on their whole spaces.** -/
theorem RNatCell.OwnCodes.family_P {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {cell : RNatCell S C finite}
    {Lc : RNatSort → LeftOpenedCode S} (h : cell.OwnCodes Lc) (L : CrossLaws (cellCodes cell Lc)) :
    ∀ s, ((openedNewCodes (cellCodes cell Lc) L).family.code s).P = 1 := by
  obtain ⟨hper, Hg, Hz, comp, kc, Dd, -, rfl⟩ := h
  exact openedNewCodes_family_P _ L fun t => by cases t <;> rfl

end SymPlGH.Evaluation.Odd.Record
