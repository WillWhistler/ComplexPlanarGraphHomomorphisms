module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWUnitRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The unit law of the right leg of the chart of the host letters at the copied point pair (Lemma 15.17)

See Section 15.

`jHostChartW_supportLeg_unit`: **`Σ_a c_S⁻¹ η(a) R̂_a = 1`**, `η` the column of the unit of the host on the wire twin
at the copied point pair, `R̂` the leg of the chart of the host letters at that pair (the premise of the unit law of
the action of the coordinates).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.EDagY Notation.CrossEY Notation.MuCY Notation.UReal Notation.WLY Notation.cSY
  SymPlGH.Evaluation.Odd.Record.Notation.padInclY

/-- **The unit law of the right leg of the chart of the host letters at the copied point pair** (Lemma 15.17):
`Σ_a c_S⁻¹ η(a) R̂_a = 1`, `η` the column of the unit of the host on the wire twin at `t₀`. -/
theorem jHostChartW_supportLeg_unit (hχ : Y.jHostChartW.hom ∈ (EActY).actual) :
    ∑ a, ((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) a) •
      supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a = 1 :=
  cellLegR_supportLeg_unit Y hχ (realize_jHostChartW_lact Y) (pairStateBlock Y (hostWireUnit Y)) (cSY)
    (left_ne_zero_of_mul (left_ne_zero_of_mul (hostAnchor_scale_ne Y))) (fun x' z => jHostChartW_unit_read Y hχ x' z)
    (fun s hs w => jHostChartW_unit_read_off Y hχ _ s hs w)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
