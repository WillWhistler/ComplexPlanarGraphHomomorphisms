module

public import SymPlGH.Paper.Section15ComponentBlocks
public import SymPlGH.Evaluation.Odd.Fine.CentreRealization

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre codes over the unit components together

Let `A` be a matching cut with unit components `κ` (`Comp A`). Given, for each component, a realization of the
centre code over a fine family (`CentreRealization d`) whose points are the graded blocks of the vacuum of the cut
on `κ` (with the trivial parity), the points over all components together are the blocks of the vacuum of `A`:

* `card_centrePoints_sum`: **the numbers of points add up to the number of blocks of the vacuum of `A`**;
* `centrePointsEquiv`: the points over all components are in bijection with the blocks of the vacuum of `A`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Odd.Fine
  SymPlGH.TwoSorted

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {A : MatchingCutAlgebra}

/-- **The points of the centre codes over all unit components are as many as the blocks of the vacuum.** -/
theorem card_centrePoints_sum (Z : Comp A → FineCodeData.CentreRealization d)
    (hZ : ∀ κ, Fintype.card (Z κ).I = (compBlocks A κ).r) :
    Fintype.card (Σ κ : Comp A, (Z κ).I) = A.vacuumChart.r := by
  rw [Fintype.card_sigma]
  simp only [hZ]
  exact card_blocks_sum

/-- **The points of the centre codes over all unit components are in bijection with the blocks of the vacuum.** -/
def centrePointsEquiv (Z : Comp A → FineCodeData.CentreRealization d)
    (hZ : ∀ κ, Fintype.card (Z κ).I = (compBlocks A κ).r) :
    (Σ κ : Comp A, (Z κ).I) ≃ Fin A.vacuumChart.r :=
  Fintype.equivFinOfCardEq (card_centrePoints_sum Z hZ)

end SymPlGH.Paper.Section15
