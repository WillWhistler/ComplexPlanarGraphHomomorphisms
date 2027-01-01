module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Fine.CarrierBim
public import SymPlGH.Evaluation.Odd.Chains.CutWire
public import SymPlGH.Evaluation.Odd.Chains.DoubleCutHost
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightMatrices
public import SymPlGH.Evaluation.Odd.Structure.OuterTransit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit laws of the cut endomorphism algebra of the pad (Lemma 15.17)

Lemma 15.17 (the two legs act by the right action of `E = S Sᵛ` on `Sᵛ`).

At the cell (`RNatCell`), the scale `hadamardClassScale · c` of the cut endomorphism algebra `E = S Sᵛ` of the pad at
the cell position is nonzero (`RNatCell.padScale_ne`), so the snakes of `S` and `Sᵛ` hold and the unit of `E` is a
unit on both sides (`RNatCell.padEnd_unit_mul`, `RNatCell.padEnd_mul_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.AY

include Y in
/-- **The scale of the cut endomorphism algebra of the pad is nonzero.** -/
theorem padScale_ne :
    hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
      chartUnitScale (Fin q) pair.leftSupport ≠ 0 := by
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨S.charts.right.referenceClass⟩
  exact mul_ne_zero (hadamardClassScale_ne_zero' _) Y.M.shoreScaleR_ne

/-- **The unit of `E = S Sᵛ` is a right unit.** -/
theorem padEnd_mul_unit :
    (ρ_ ((AY).M ⊗ (AY).Md)).inv ≫ (((AY).M ⊗ (AY).Md) ◁ (AY).unit) ≫ (AY).mul = 𝟙 ((AY).M ⊗ (AY).Md) :=
  EndAlgebra.mul_unit_of_snakeDual _ (BimCat.cutEnd_snakeDual (padScale_ne Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell
