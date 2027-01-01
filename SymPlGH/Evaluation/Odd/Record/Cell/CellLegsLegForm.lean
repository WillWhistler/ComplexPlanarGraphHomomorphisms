module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramPlanar
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of the comparison codes by the legs of the chart of the host letters at the copied pin
(Lemma 15.17)

See Lemma 15.17.

On the split coordinates of the opened word `X X` of a comparison code (`cellPinProdE`), the
scaled action of the legs of the chart of the host letters with the pin moved is `c R̂_a ⊗ L_b` at the copied point pair
and zero at the other pairs (`cellPinAct_legForm`, from `cellPinAct_prodE_of_legSupport`): the premise `hA` of
`middleAction_mul_of_legs` and of `coordPointAct_gram_of_orth`, with `R̂ = supportLeg` of the chart and `L = cellMidL`
of its left leg. On the first fused letter the action of the legs is this action (`cellLegsAct_zero_eq`); on the second
it is this action read along the source `pairOneSrc` (`cellLegsAct_one_eq`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY


/-- A scalar times a cut Kronecker product. -/
theorem smul_ite_kron {A B : Type} [Fintype A] [Fintype B] (c : ℂ) (p : Prop) [Decidable p] (M : Matrix A A ℂ)
    (N : Matrix B B ℂ) :
    c • (if p then M ⊗ₖ N else 0) = if p then (c • M) ⊗ₖ N else 0 := by
  split_ifs <;> simp [Matrix.smul_kronecker]

set_option maxHeartbeats 800000 in
/-- **The scaled legs of a comparison code at the copied pin** (Lemma 15.17): on the split coordinates
`cellPinProdE`, `c P(w) = (c R̂_a) ⊗ L_b` at the copied point pair and `0` elsewhere, `P` the action
of the legs of the chart of the host letters with the pin moved. -/
theorem cellPinAct_legForm {w₀ : List (Fin (Charged.dLetters period))} (hw : w₀ = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (w : openedIdx S w₀) :
    c • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) hw) w) =
      if (cellPinProdE Y hw w).1 = cellPairPt S then
        (c • supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) (cellPinProdE Y hw w).2.1) ⊗ₖ
          cellMidL Y (cellLegL Y Y.jHostChartW) (cellPinProdE Y hw w).2.2
      else 0 := by
  have hχ := jHostChartW_actual Y
  have h := cellPinAct_prodE_of_legSupport Y hw (jRealWord_pair_wire Y) (jRealWord_pair_wire Y)
    (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) (cellLegL_cut Y Y.jHostChartW) (cellLegRChart Y Y.jHostChartW)
    (cellMidR_legR_jHostChartW Y hχ) (cellPinProdE Y hw w)
  have hback := congrArg (fun v => c • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
    (Equiv.cast (congrArg (openedIdx S) hw) v)) ((cellPinProdE Y hw).symm_apply_apply w)
  refine hback.symm.trans ?_
  rw [h]
  exact smul_ite_kron c _ _ _

/-- The action of the legs on the first fused letter is the action with the pin moved. -/
theorem cellLegsAct_zero_eq (Dt : RNatSort → OpenedCode S)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (w : openedIdx S (Dt (RNatSort.comp 0)).word) :
    Y.cellLegsAct Dt Y.jHostChartW hw 0 w =
      cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 0)) w) :=
  ite_eq_left rfl

set_option maxHeartbeats 800000 in
/-- The action of the legs on the second fused letter is the action with the pin moved read along the source. -/
theorem cellLegsAct_one_eq (Dt : RNatSort → OpenedCode S)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (w : openedIdx S (Dt (RNatSort.comp 1)).word) :
    c • Y.cellLegsAct Dt Y.jHostChartW hw 1 w =
      (pairOneSrc (period := period) D)ᴴ * (c • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
        (cast (congrArg (openedIdx S) (hw 1)) w)) * pairOneSrc (period := period) D := by
  have e : Y.cellLegsAct Dt Y.jHostChartW hw 1 w = openedActOne D (fun x => cellPinAct Y (cellLegR Y Y.jHostChartW)
      (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 1)) x)) w := ite_eq_right (by decide)
  rw [e]
  show c • ((pairOneSrc (period := period) D)ᴴ * cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
      (cast (congrArg (openedIdx S) (hw 1)) w) * pairOneSrc (period := period) D) = _
  rw [Matrix.mul_smul, Matrix.smul_mul]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
