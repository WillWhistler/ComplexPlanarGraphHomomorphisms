module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJWordPointThetaUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsLegForm
public import SymPlGH.Evaluation.Odd.Codes.CoordMidFreeSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A column of a code on the word of two host letters acts by the legs at the copied pair (Lemma 15.17)

Lemma 15.17 (the first position map: a vector of the centre on the first host letter beside
the unit of the second; the two legs act by the right action on `Sᵛ` and the left action on `S` at the matching cut).

For a code on the word of two host letters and a column `c` of its range whose reading at the copied point pair is a
sum over the pins of a free first factor `u₁ₓ(a)` times the factor of the unit of the host letters at `x`, the action
of the scaled legs of the chart of the host letters on that column is the right leg on the first factor at the copied
pair, beside the identity: `Σ_y c_y Σ_w E(w, y) (k P(w)) = (Σ_a u₁ₜ₀(a) k R̂_a) ⊗ 1` (`jWordCode_column_legs`).
The left leg kills the unit factors at the other pins and is the identity at the copied pin
(`jHostChartW_legL_unit`, `cellMidL_unitLegL_kill`); the scaled legs live at the copied pair (`cellPinAct_legForm`).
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
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF

variable {Y} {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord}

set_option maxHeartbeats 1600000 in
/-- **A column of a code on the word of two host letters acts by the legs at the copied pair**:
when the column read at the copied pair is `Σ_x u₁ₓ(a) (c_S⁻¹ η_x(b))`, `η` the unit of the host letters,
`Σ_y c_y Σ_w E(w, y) (k P(w)) = (Σ_a u₁ₜ₀(a) • k R̂_a) ⊗ 1`. -/
theorem jWordCode_column_legs (K : CellWordCode Y Y.jWord e mu u)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (k : ℂ) (c : K.codeR.H → ℂ)
    (u₁ : oneSlotPt S → Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ)
    (hu : ∀ a b, ∑ y, K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b))) y * c y =
      ∑ x, u₁ x a * ((cSY)⁻¹ * unitLegL Y (hostLetterUnit (Y := Y)) x b)) :
    ∑ y, c y • ∑ w, K.embR w y • (k • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
        (cast (congrArg (openedIdx S) hw) w)) =
      (∑ a, u₁ (cellPairPt S) a • (k • supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a)) ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  have hχ := jHostChartW_actual Y
  have hχL : Y.jHostChartL.hom ∈ (EActY).actual := jHostChartL_actual_of_W Y hχ
  have hfl : (hostLetterUnit (Y := Y)).hom ∈ (EActY).actual := hostLetterUnit_actual
  have hL : ∑ b, ((cSY)⁻¹ * unitLegL Y (hostLetterUnit (Y := Y)) (cellPairPt S) b) •
      cellMidL Y (cellLegL Y Y.jHostChartW) b = 1 := by
    simp only [unitLegL_hostLetterUnit Y]
    exact jHostChartW_legL_unit Y hχ
  have hL₀ : ∀ x, x ≠ cellPairPt S → ∑ b, ((cSY)⁻¹ * unitLegL Y (hostLetterUnit (Y := Y)) x b) •
      cellMidL Y (cellLegL Y Y.jHostChartW) b = 0 := fun x hx => by
    have k0 := cellMidL_unitLegL_kill Y hfl (cellLegL_actual Y hχL) Y.hostPinCuts hx
    simp only [← cellMidL_legL_chartL Y, ← smul_smul, ← Finset.smul_sum]
    exact (congrArg (fun M => (cSY)⁻¹ • M) k0).trans (smul_zero _)
  exact coordMid_column_of_support_sum K.embR ((cellPinProdE Y hw).trans (Equiv.prodAssoc _ _ _).symm)
    (cellPairPt S) (fun a => k • supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a)
    (cellMidL Y (cellLegL Y Y.jHostChartW))
    (fun w => k • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
      (cast (congrArg (openedIdx S) hw) w))
    (fun w => cellPinAct_legForm Y hw k w) c u₁ (fun x b => (cSY)⁻¹ * unitLegL Y (hostLetterUnit (Y := Y)) x b)
    (fun a b => hu a b) hL₀ hL

end RNatCell

end SymPlGH.Evaluation.Odd.Record
