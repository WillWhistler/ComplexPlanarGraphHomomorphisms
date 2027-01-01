module

public import SymPlGH.Evaluation.Odd.Record.PairPassSwap
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodesPlacement

/-!
# The pair carrier over a family of codes of Theorem 13.16 and Lemma 13.19 is its own mate (Section 15)

Section 15 (the pair `V^v V` of a fused letter), Section 14 (the mate of a
carrier).

The pair carrier `P₁ ⊗ (P₂ ⊗ 1)` of two carriers with `P₂` the mate of `P₁` is its own mate through the exchange of
its two letters (`FrobCodeFamily.Carrier.pair_mateOf`): its block at `(h', h)` is `Σ_m B¹_(m,h) ⊗ B²_(h',m)`, and
`B²_(h',m) = conj B¹_(m,h')`. The two letters `l(s, e)`, `l(s, −e)` of the pair of a fused letter are dual, and the
charged letters and their duals are mates, so the pair carrier of the new codes is its own mate
(`FrobNewCodes.frobPairCarrier_mateOf`): the premise `hm` of `carriedSuppW₃_comm_leftMulM`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The pair carrier of a carrier and its mate is its own mate** through the exchange of its two letters. -/
theorem pair_mateOf (P₁ P₂ : F.Carrier X) (hm : P₂.MateOf P₁ (Equiv.refl X)) :
    (P₁.tensor (P₂.tensor (Carrier.unitC F))).MateOf (P₁.tensor (P₂.tensor (Carrier.unitC F)))
      (SymPlGH.Evaluation.Frames.CodeFamily.Carrier.pairLetterSwap X) := by
  intro s y₂ h' h y
  have inner : ∀ a b, passageBlock ((P₂.tensor (Carrier.unitC F)).pass s) a b =
      passageBlock (P₂.pass s) a b ⊗ₖ (1 : Matrix Unit Unit ℂ) := fun a b => by
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Finset.sum_eq_single a]
    · rw [Carrier.unitC_pass, coordinateCodeExchange_block, ite_eq_left rfl]
    · intro m _ hma
      rw [Carrier.unitC_pass, coordinateCodeExchange_block, ite_eq_right (Ne.symm hma), kronecker_zero]
    · simp
  have hB : ∀ a b (u v : X), passageBlock (P₂.pass s) a b u v = starRingEnd ℂ (passageBlock (P₁.pass s) b a u v) :=
    fun a b u v => hm s u a b v
  have key : passageBlock ((P₁.tensor (P₂.tensor (Carrier.unitC F))).pass s) h' h y₂ y =
      starRingEnd ℂ (passageBlock ((P₁.tensor (P₂.tensor (Carrier.unitC F))).pass s) h h'
        (SymPlGH.Evaluation.Frames.CodeFamily.Carrier.pairLetterSwap X y₂)
        (SymPlGH.Evaluation.Frames.CodeFamily.Carrier.pairLetterSwap X y)) := by
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage]
    simp only [inner]
    obtain ⟨x₁, y₁, u₁⟩ := y₂
    obtain ⟨x₂, y₂', u₂⟩ := y
    simp only [Matrix.sum_apply, kroneckerMap_apply, SymPlGH.Evaluation.Frames.CodeFamily.Carrier.pairLetterSwap,
      Equiv.coe_fn_mk, Matrix.one_apply, hB, map_sum, map_mul, Complex.conj_conj, ite_true, map_one]
    exact Finset.sum_congr rfl fun m _ => by ring
  exact key

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S)

/-- **The pair carrier of the new codes is its own mate** through the exchange of its two letters (for Lemma 15.17): the
second letter of the pair is the dual of the first, and the charged letters and their duals are mates. -/
theorem frobPairCarrier_mateOf (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) (j : Fin 2) :
    (frobPairCarrier period N.V' N.W' j).MateOf (frobPairCarrier period N.V' N.W' j)
      (SymPlGH.Evaluation.Frames.CodeFamily.Carrier.pairLetterSwap (Fin q)) := by
  refine FrobCodeFamily.Carrier.pair_mateOf _ _ fun s y₂ h' h y => ?_
  have hm := N.charged_mates C finite
    (Charged.chargeOf period (Charged.dletter period (decide (j = 1))
      (ExpansionTable.pairDeg period (decide (j = 1)))))
  rw [← Charged.chargeOf_ddual, Charged.ddual_dletter, ExpansionTable.neg_pairDeg] at hm
  exact hm s y₂ h' h y

end FrobNewCodes

end SymPlGH.Evaluation.Odd.Record
