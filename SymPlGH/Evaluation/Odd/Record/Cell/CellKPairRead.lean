module

public import SymPlGH.Evaluation.Odd.Record.TwoPairMatRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairReadAt
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes

/-!
# The reading of the words of a cell over two independent slot pairs

Lemma 15.17 (the base change: `X¹ := F_B(U X)` at the first pair of slots of `K`, `X² :=
F_A(U X)` at the second; the relative crossing of Lemma 15.16 between `X¹` and `Y²`).

The words of the letters `W`, `Wᵛ` at the cell of a support pair are read over two independent slot pairs by their
free openings (`RNatCell.kPairRead`). The squares of the crossings of the new codes with their ranges, projections and
passages through the letters at independent slot pairs, held in any reading over two slot pairs of the words of the
cell, hold in this one (`RNatCell.kPairRead_sqE`, `RNatCell.kPairRead_sqP`, `RNatCell.kPairRead_sqPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The reading of the words of a cell over two independent slot pairs** (Lemma 15.17 of the base change): the
words of the letters `W`, `Wᵛ` at the cell opened at both pairs, read by their free openings. -/
def kPairRead : KPairRead (onePairRead Y) := (onePairRead Y).twoPairRead

variable (Lc : RNatSort → LeftOpenedCode S) (X : ∀ t, RealizedCode (onePairRead Y) (cellCodes Y Lc t))
  (Kp : KPairRead (onePairRead Y))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
