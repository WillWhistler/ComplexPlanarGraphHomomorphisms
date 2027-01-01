module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLamCrossOf

/-!
# The chart through `Λ` crosses the right actions of the blocks at every cell (Lemma 15.17)

See Lemma 15.17.

At every cell the chart of every block and the chart through `Λ` cross in `W Wᵛ` through the passage of the vacuum
strand of the block (`RNatCell.cellChartLamCross`), so the right leg of the chart of the host letters through `Λ`
crosses the right actions of the two blocks (`cellsJLegsCross`, the premise `CellsJLegsCross` of the readers of the
comparison codes).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word

/-- **The right leg of the chart of the host letters through `Λ` crosses the right actions of the two blocks at every
cell** (Lemma 15.17). -/
theorem cellsJLegsCross :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (finite : C.HasFiniteRawType)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
      cell.LegsCrossBlocks cell.jHostChartLam :=
  fun _ _ _ _ _ _ cell => cell.legsCrossBlocks_jHostChartLam_cell

end SymPlGH.Evaluation.Odd.Record
