module

public import SymPlGH.Paper.LabelWireNumberingsFull

/-! # Lemma 13.26 with a single specified product of bimodule maps -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsBimoduleMaps

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsFamilyTree SymPlGH.Evaluation.Frames
open SymPlGH.Paper.StepsCommutativeCode
open scoped Matrix Kronecker

/-- **Lemma 13.26.** The product in the action, composition, adjoint and tensor laws
has the defining value on every relative pure tensor, hence is the unique map of part (a). -/
theorem bimoduleMaps_tensor_full {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)
    (full : Fintype.card (F.X s) = n + 2) {k : ℕ} (R : (F.single s).SlotResolution (codeSort n) k)
    {Y Y' Y'' X X' X'' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    [Fintype X''] [DecidableEq X'']
    (P : (F.single s).Carrier Y) (P' : (F.single s).Carrier Y') (P'' : (F.single s).Carrier Y'')
    (Q : (F.single s).Carrier X) (Q' : (F.single s).Carrier X') (Q'' : (F.single s).Carrier X'')
    (T : Matrix (Fin k × Y') (Fin k × Y) ℂ) (T' : Matrix (Fin k × X') (Fin k × X) ℂ)
    (hT : IsBimod (famRegAlg R) (famRefPass R P) (famRefPass R P') T)
    (hT' : IsBimod (famRegAlg R) (famRefPass R Q) (famRefPass R Q') T') :
    (∀ v v', bimTensor (famRefPass R P) T T' *ᵥ relTensorP (famRegAlg R) (famRefPass R P) v v' =
      relTensorP (famRegAlg R) (famRefPass R P') (T *ᵥ v) (T' *ᵥ v')) ∧
    type_of% (bimoduleMaps_full F s n full R P P' P'' Q Q' Q'' T T' hT hT') :=
  ⟨bimTensor_relTensorP (famRegAlg R) (famRefPass R P) (famRefPass R P')
      (famRefPass R Q) (famRefPass R Q') T T' hT hT',
    bimoduleMaps_full F s n full R P P' P'' Q Q' Q'' T T' hT hT'⟩

/-- **Lemma 13.26 (maps with a numbering adjoined).** The printed statement: `bimoduleMaps_tensor_full`. -/
alias bimoduleMaps := bimoduleMaps_tensor_full

end SymPlGH.Paper.StepsBimoduleMaps
