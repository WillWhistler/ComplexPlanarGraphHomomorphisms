module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarries
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.CompJPointInputsOn
public import SymPlGH.Evaluation.Odd.Codes.PlaceKroneckerConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The action of the second comparison code by the legs of the chart is faithful (Section 15)

Lemma 15.17 (on the second read along the source; the copy unit of (i, j) acts on the
pair as the projection onto Y_(ij)), Section 15, Lemma 15.17 (the copy form of the passages).

The comparison code of the second fused letter acts by the action with the pin moved of the legs of the chart read
along the unitary `U = U₁ ⊗ U₂` of the grades of `l(R, 1)` and `l(R, −1)` (`openedActOne`). On the split coordinates
`(t, (a, b))` this is `[t = t₀] (U₁ᴴ R'_a U₁) ⊗ (U₂ᴴ L_b U₂)`. With the passage of the code through the first letter of
its pair in copy form with matrix moves, the left legs orthogonal to the rows of the coefficients
`emb((t₀, (a, b)), l)`, the right legs compressed to the copy carried back along `U₁` orthogonal to their columns, and
the coefficients independent, a combination of the slices vanishes only at zero (`cellLegsAct_comp1_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.U1Y_U2Y_etc

/-- **The action of the second comparison code by the legs of the chart, on the split coordinates**
(for Lemma 15.17): it lives at the copied point pair, where it is the product of the legs read along
the unitaries of the grades
of the letters of the pair. -/
theorem cellLegsAct_comp1_prodE (Dt : RNatSort → OpenedCode S)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word =
      keptWord Y ((Y.jRealWord ⊗ Y.jRealWord) ⊗ (Y.jRealWord ⊗ Y.jRealWord)))
    (x' : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)) ×
      Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)))) :
    Y.cellLegsAct Dt Y.jHostChartW hw 1 ((cellPinProdE Y (hw 1)).symm x') =
      if x'.1 = cellPairPt S then
        (((U1Y))ᴴ * (LegRY) x'.2.1 *
          (U1Y)) ⊗ₖ
        ((U2Y)ᴴ * (LegLY) x'.2.2 *
          (U2Y))
      else 0 := by
  have h0 := cellPinAct_prodE_of_legSupport Y (hw 1) (jRealWord_pair_wire Y) (jRealWord_pair_wire Y)
    (cellLegR_actual Y (jHostChartW_actual Y)) (cellLegL_actual Y (jHostChartW_actual Y))
    (cellLegL_cut Y Y.jHostChartW) (cellLegRChart Y Y.jHostChartW)
    (cellMidR_legR_jHostChartW Y (jHostChartW_actual Y)) x'
  show (pairOneSrc (period := period) D)ᴴ * cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
    (Equiv.cast (congrArg (openedIdx S) (hw 1)) ((cellPinProdE Y (hw 1)).symm x')) * pairOneSrc (period := period) D = _
  rw [h0]
  split_ifs
  · exact Codes.kron_legs_conj _ _ _ _
  · rw [Matrix.mul_zero, Matrix.zero_mul]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
