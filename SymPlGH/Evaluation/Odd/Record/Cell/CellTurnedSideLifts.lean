module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacUnitPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaCrossed
public import SymPlGH.Evaluation.Odd.Structure.ChartPadActions
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartMul
public import SymPlGH.Evaluation.Odd.Chains.EndPairMid
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaCrossedRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadEndUnits
public import SymPlGH.Evaluation.Odd.Structure.BalancedPointComm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The turned actions of the host on the two letters commute with the chart legs, per lift (Lemma 15.17)

Lemma 15.17 (one supported vacuum block `B` with its passage `r_{B,C}`; the opposite action and the right
trace).

At the cell (`RNatCell`) the range of the block `b` is the letter of the lift `b` beside the normalized unit state of
the other lift (`cellBlockRange`), an isometry whose range projection commutes with the reverse of the vacuum passage
(`cellBlockRange_iso`, `cellBlockRange_rule`). With these ranges:

* `turnedSide_comm_lifts`: **the turned left action of the host on `Sᵛ` commutes with the right action of the chart
  leg**, the two blocks acting by their passages and the right actions of their legs `F_b = w_b ι Ev χ`;
* `turnedSideL_comm_lifts`: **the turned right action of the host on `S` commutes with the left action of the chart
  leg**, the right crossed laws of the legs supplied by `hostLeg_crossed_right`.

The remaining premises are the passages `p_b` of the blocks through the letter and their naturality `hpf_b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair

namespace RNatCell

open scoped Notation.ExtCY_2 Notation.QPY_2 Notation.CrossEY Notation.EDagCY Notation.JRgY Notation.etaY Notation.dltY
  Notation.muCY Notation.ShcY_ActcY Notation.RlY Notation.RCoY_2 Notation.dBY Notation.LiftsY_2 Notation.RvY
  Notation.VIY Notation.VpY Notation.VY Notation.LawY Notation.FamY_2 Notation.VCY_RwY Notation.wQP Notation.AY
  Notation.EvY Notation.LamY Notation.HvY Notation.EDagRY Notation.IncLY Notation.CabY Notation.CoW Notation.VacLY
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The range of the block `b`**: the letter of the lift `b` beside the normalized unit state of the other lift. -/
def cellBlockRange : (b : Bool) → RlY ((LiftsY) b).range ⟶ RvY
  | true => ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ Y.cellVacUnitState false)).hom
  | false => ((λ_ ((LiftsY) false).range).inv ≫ (Y.cellVacUnitState true ▷ ((LiftsY) false).range)).hom

/-- The range of a block is an isometry. -/
theorem cellBlockRange_iso : ∀ b, Y.cellBlockRange b ≫ (dBY).adjoint (Y.cellBlockRange b) = 𝟙 _
  | true => Y.cellUnitRangeT_iso _ (Y.cellVacUnitState_iso false)
  | false => Y.cellUnitRangeF_iso _ (Y.cellVacUnitState_iso true)

/-- The range projection of a block commutes with the reverse of the vacuum passage. -/
theorem cellBlockRange_rule : ∀ b, ((RCoY) ◁ ((dBY).adjoint (Y.cellBlockRange b) ≫ Y.cellBlockRange b)) ≫
    (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫ (((dBY).adjoint (Y.cellBlockRange b) ≫ Y.cellBlockRange b) ▷ (RCoY))
  | true => Y.cellUnitRangeT_rule'
  | false => Y.cellUnitRangeF_rule'

set_option hygiene false in
local notation "DBY" b:max => RlY ((LiftsY) b).range

set_option hygiene false in
local notation "WBY" b:max => Y.cellBlockRange b

set_option hygiene false in
local notation "IBY" b:max => Y.cellBlockRange_iso b

set_option hygiene false in
local notation "RBY" b:max => Y.cellBlockRange_rule b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
