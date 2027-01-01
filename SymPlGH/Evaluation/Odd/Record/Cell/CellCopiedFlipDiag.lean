module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag

/-!
# The copied points cross the codes with the comparison codes on their sub-codes literally (Lemma 15.17)

See Section 15.

The codes of a cell with the comparison codes on their pin-summed sub-codes (`sortsLeftD`) are given on the ranges of
their words, so their projections are the identity (`RNatCell.sortsLeftD_code_P`), and the mixed point flips give the
blocks `[x = x₀]` of the passage of each outer code through each of them at the input of the copied point
(`RNatCell.sortsLeftD_copiedFlip`, by `OpenedCode.copiedFlip_of_P_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The codes with the comparison codes on their sub-codes have identity projections**: they are given on the
ranges of their words. -/
theorem sortsLeftD_code_P (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)) (t : RNatSort) :
    (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).code.P = 1 := by
  cases t <;> rfl

/-- **The copied points cross the codes with the comparison codes on their sub-codes literally**
(for Lemma 15.17): at every sort, the blocks of the passage of each outer code through the code at
the input of the copied point
are `[x = x₀]` (the premise `hflip` of the head cuts and piece counts at these codes). -/
theorem sortsLeftD_copiedFlip (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)) (t : RNatSort) (o : Bool)
    (x : S.outer.X o) :
    passageBlock (oldMix S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).code
      (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb o) x
      (copiedPt S o) = if x = copiedPt S o then 1 else 0 :=
  OpenedCode.copiedFlip_of_P_one (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t) (Y.sortsLeftD_code_P hper sc kc Dd t)
    o x

end RNatCell

end SymPlGH.Evaluation.Odd.Record
