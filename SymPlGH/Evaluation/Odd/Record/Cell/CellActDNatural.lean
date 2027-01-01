module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellActDState
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedScaledCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosELiftCommutes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLeftAct
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPassCutNat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The strands of the vacuum lifts are natural for the right chart actions of the blocks on `d` (Lemmas 15.16 and 15.17)

Lemma 15.16 (the anchor rule on the block of a position), Lemmas 15.16 and 15.17.

`RNatCell.strand_natural_cellActD`: **the strand of every vacuum lift passes the right `C`-action of every block on
`d`**: the action carries the product state of `d ⊗ B_b` to the scale of the chart times the state of `d` cut by the
position of the cell (`cellActD_state`), the position acts equally on both sides of the lift range
(`cellPosE_lift_unitCommutes`), and the action is supported on the cut at its output; the anchor rule at the position
for a multiple of the cut state (`Realized.natural_of_scaledCutState`) applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.FamY Notation.StrandY_2 Notation.EActY Notation.EDagCY Notation.PosEY Notation.cSY
  Notation.PosLY

/-- **The strand of every vacuum lift passes the right `C`-action of every block on `d`** (Lemma 15.16 on the block of
the position of the cell, Lemmas 15.16 and 15.17): the action is supported on the cut by the position at its output
and carries the product state to the scale of the chart times the cut state of `d`. -/
theorem strand_natural_cellActD (x b : Bool) (hcup : cupWire Y ∈ (EActY).actual) :
    (cellLiftLetter Y x ◁ cellActD Y b) ≫ (StrandY x).pass (wireListWord Y [true]) =
      (StrandY x).pass (wireListWord Y [true] ⊗ blockWord Y b) ≫ (cellActD Y b ▷ cellLiftLetter Y x) := by
  have hg := cellActD_state Y b
  have hs := cellActD_support Y b
  have hz := PosLY x
  have hact := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (cellActD_actual Y hcup b)
  have h := (AlphY).natural_of_scaledCutState ((FamY).law x) ((FamY).rule x) ((FamY).states x)
    (cellActD Y b).hom (cSY) (chartScale_ne Y) hz hg hs hact
  exact InducedCategory.hom_ext h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
