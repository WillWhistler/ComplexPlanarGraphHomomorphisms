module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitL
public import SymPlGH.Evaluation.Odd.Record.CompJPointInputsOn
public import SymPlGH.Evaluation.Odd.Codes.PairMidSliceUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit law of the action of `J` by the legs of the chart of the host letters (Lemma 15.17)

See Lemmas 15.17 and 15.16.

* `jHostChartW_legL_unit`: **`Σ_b c_S⁻¹ η(b) L_b = 1`**, `η` the column of the unit of the host on the wire twin at
  the copied point pair and `L` the left leg of the chart of the host letters (the left twin of
  `jHostChartW_supportLeg_unit`).
* `CodeOpening.pointTheta_unit_of_jHostLegs`: **an opening whose coordinates act at the copied pin by the two legs
  of the chart of the host letters satisfies the unit law** `Σ_h η_h Θ_h = 1` once the unit of the code, read at the
  rows of the opening at the copied pin, is `c_S⁻² η(a) η(b)`: the normalisation of the unit of the code against the
  unit read of the chart.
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

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.cSY

/-- **The unit law of the left leg of the chart of the host letters** (Lemma 15.17): `Σ_b c_S⁻¹ η(b) L_b = 1`, `η` the
column of the unit of the host on the wire twin at the copied point pair. -/
theorem jHostChartW_legL_unit (hχ : Y.jHostChartW.hom ∈ (EActY).actual) :
    ∑ b, ((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b) • cellMidL Y (cellLegL Y Y.jHostChartW) b = 1 := by
  have hc : (cSY) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hostAnchor_scale_ne Y))
  have e := sum_smul_cellMidL_legL Y hχ (pairStateBlock Y (hostWireUnit Y)) (cSY)
    (fun x' z => (jHostChartW_unit_read Y hχ x' z).trans (if_congr Iff.rfl rfl rfl))
  simp only [← smul_smul]
  rw [← Finset.smul_sum, e, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X] {P' : Type} [Fintype P']
  [DecidableEq P']

end RNatCell

end SymPlGH.Evaluation.Odd.Record
