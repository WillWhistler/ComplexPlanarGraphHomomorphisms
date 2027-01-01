module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Core.AlgebraicMatrixEntries

/-!
# The slices of the host action of the centre are algebraic (Lemmas 15.17 and 13.19)

The slice at `h` of the host action of the centre is `(Σ_w emb_(w h) A_w) ⊗ 1` (`placeSlice_centreHostAction`); its
entries are algebraic when those of the coordinates `A_w` are, the isometry `emb` of an opened code having algebraic
entries (`centreHostAction_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Decision.Spaces Word
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker


variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

namespace ResolvedChargedData

/-- **The slices of the host action of the centre are algebraic** when the coordinates act by algebraic matrices. -/
theorem centreHostAction_algebraic {A : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ}
    (hA : ∀ j w a b, IsAlgebraic ℚ (A j w a b)) (j : Fin 2)
    (h : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H) :
    ∀ u v, IsAlgebraic ℚ (placeSlice (centreHostAction Dt L A j) h u v) := by
  rw [placeSlice_centreHostAction]
  refine SymPlGH.AlgEntries.kronecker (fun a b => ?_) SymPlGH.AlgEntries.one
  simp only [openedVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact SymPlGH.AlgEntries.sum _ _ fun w _ => ((Dt RNatSort.centre).embAlgebraic w h).mul (hA j w a b)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
