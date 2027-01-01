module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsCrossOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairMidMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartLMul
public import SymPlGH.Evaluation.Odd.Chains.PadPairMid

/-!
# The chart of the host letters into the middle pair is multiplicative (Lemma 15.17)

Section 15 (the product of the middle pair),
Lemma 15.17 (the chart of the two blocks).

* `cellPairMid_padUnitors`: the product `cellPairMid` of the middle pair of the one-letter words restricts through the
  unitors to the product `cellPairMul` of `W Wᵛ` through the cap;
* `cellHostChartPad_mul`: **the chart of the host letters on the word of the two probes, moved to the one-letter
  words, carries the scaled product of the host to the product of the middle pair**:
  `(χ ⊗ χ) ≫ cellPairMid = jHostMulL ≫ χ` for `χ = jHostChartL ≫ cellPadUnitors`.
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The product of the middle pair of the one-letter words restricts to the product of `W Wᵛ` through the cap.** -/
theorem cellPairMid_padUnitors :
    (cellPadUnitors Y ⊗ₘ cellPadUnitors Y) ≫ cellPairMid Y = cellPairMul Y ≫ cellPadUnitors Y := by
  have h := Chains.pairMid_pad (W := cellW Y) (V := cellWv Y) (A := wireListWord Y [false])
    (B := wireListWord Y [true]) _ _ _ (by exact Iso.inv_hom_id _) (cellRightActD Y) (cellRightCap Y)
    (cellPad_rightActD Y)
  have e := cellPairMid_eq_rightAct Y
  have w : (cellPadUnitors Y ⊗ₘ cellPadUnitors Y) ≫ (α_ (wireListWord Y [false]) (wireListWord Y [true])
      (wireListWord Y [false] ⊗ wireListWord Y [true])).hom ≫ (wireListWord Y [false] ◁ cellRightActD Y) =
      cellPairMul Y ≫ cellPadUnitors Y := by
    refine h.trans ?_
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact (congrArg ((cellPadUnitors Y ⊗ₘ cellPadUnitors Y) ≫ ·) e).trans w

/-- **The chart of the host letters into the middle pair of the one-letter words is multiplicative.** -/
theorem cellHostChartPad_mul :
    ((Y.jHostChartL ≫ cellPadUnitors Y) ⊗ₘ (Y.jHostChartL ≫ cellPadUnitors Y)) ≫ cellPairMid Y =
      Y.jHostMulL ≫ Y.jHostChartL ≫ cellPadUnitors Y := by
  have a := cellPairMid_padUnitors Y
  have b := jHostChartL_mul Y
  have t := MonoidalCategory.tensorHom_comp_tensorHom Y.jHostChartL Y.jHostChartL (cellPadUnitors Y)
    (cellPadUnitors Y)
  exact (congrArg (· ≫ cellPairMid Y) t.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg ((Y.jHostChartL ⊗ₘ Y.jHostChartL) ≫ ·) a).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ cellPadUnitors Y) b).trans (Category.assoc _ _ _)))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
