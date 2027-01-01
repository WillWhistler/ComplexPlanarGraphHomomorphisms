module

public import SymPlGH.Evaluation.Odd.Chains.ChartLeftActState
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassLambda
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortMulRead
public import SymPlGH.Evaluation.Odd.Chains.WireHostCForm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The left action of the chart of the host letters on the letter `W` at the cell (Section 15)

Lemmas 15.16 and 15.17 (`d = c⁻¹ ev`).

At the cell (`RNatCell`), with `Λ` the projection onto the crossed commutant of the host and `χ` the chart of the host
letters on the pad followed by the inclusion of the pad into `W Wᵛ` (`jHostChartL`):

* `cellChartActW`: the action of `W Wᵛ` on the letter `W` through the evaluation of the wire, normalized by the scale
  `c` of the chart unit;
* `chartLeftAct`: **the map of words `Q P W → W`**, `(Λ χ ⊗ 1)` followed by that action;
* `chartLeftAct_state`: **it carries the product of the unit of the host with the seed to the seed cut by the
  position of the cell** (`Λ` fixes the unit, `χ` carries it to `c` times the cut coevaluation);
* `chartLeftAct_actual`, `chartLeftAct_ract_actual`: it is actual, and so is its product with the dual letter followed
  by the right action of the position;
* `cellChartActWd`, `chartRightAct`, `chartRightAct_state`, `chartRightAct_actual`, `chartRightAct_ract_actual`: the
  same for the right action of `Λ χ` on the dual letter `Wᵛ`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.PosEY Notation.cSY
  Notation.WLY Notation.eBY Notation.padInclY Notation.AY Notation.LamY Notation.ShcY_ActcY Notation.RlY Notation.RCoY_2
  Notation.wQP

set_option hygiene false in
local notation "cutιY" => BimCat.cutι (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WLY)
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))


include Y in
/-- The scale of the chart unit is nonzero. -/
theorem chartScale_ne : (cSY) ≠ 0 :=
  SymPlGH.Evaluation.Odd.Record.RNatCell.padScale_ne Y

include Y in
/-- **The inverse of the scale of the chart unit is the value of a nonzero element of the field**:
`c⁻¹ = (q / h_R)^(1/2) |S_L|^(-1/2)`. -/
theorem chartScale_inv_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧
    D.presentation.field.complexEmbedding t = (cSY)⁻¹ := by
  have hR : 0 < Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :=
    Fintype.card_pos_iff.mpr ⟨S.charts.right.referenceClass⟩
  have hRq : Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ≤ q := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact Nat.div_le_self _ _
  have hL : 0 < pair.leftSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  have hLq : pair.leftSupport.card ≤ q := by
    have h := Finset.card_le_univ pair.leftSupport
    rwa [Fintype.card_fin] at h
  obtain ⟨t₁, ht₁, e₁⟩ := exists_root_sqrt Y.roots hRq hR
  obtain ⟨t₂, ht₂, e₂⟩ := exists_root_sqrt Y.roots hLq hL
  refine ⟨t₁ * t₂⁻¹, mul_ne_zero ht₁ (inv_ne_zero ht₂), ?_⟩
  rw [map_mul, map_inv₀, e₁, e₂, chartUnitScale_eq S.charts.left, mul_inv]
  unfold hadamardClassScale
  rw [Complex.ofReal_inv, inv_inv]

/-! ### Actuality -/

/-! ### The right action of the chart on the dual letter -/

end RNatCell

end SymPlGH.Evaluation.Odd.Record
