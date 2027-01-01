module

public import SymPlGH.Evaluation.Odd.Record.CarriedCancelOpened
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The carried fibres of the comparison codes cancel their first passage (Lemma 15.17)

Lemma 15.17 (the reader of the pair by the passed partition of the actions of the points),
Lemma 15.17.

The slices of the action of a comparison code realized in an opened word are the passed partition
`ρ_y = Σ_k Q_k (S_(ky) ⊗ 1)` of the actions `Q_k` of its points in the middle through its first half-passage
(`openedPointAction_slice_passed`), so the carried fibre through the pair is `C_h = Σ_k (1 ⊗ conj(S_(kh)) ⊗ 1) Q_kᴴ`
(`openedPointAction_carried_cancel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

open scoped Notation.A1

/-- **The slices of the action of a comparison code are the passed partition through its first half-passage.** -/
theorem openedPointAction_slice_passed
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (j : Fin 2) (y : (Dt (RNatSort.comp j)).code.H) :
    placeSlice (openedPointAction Dt L Act j) y = ∑ k, middleAction (Dt (RNatSort.comp j)).emb (Act j) k *
      (codeBlock (A1 j (RNatSort.comp j)) k y ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
  refine (CodeOpening.pointAction_slice (openedCodeOpening Dt L (RNatSort.comp j)) j (Act j) y).trans ?_
  show refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
    (Sum.inr (RNatSort.comp j))) id (middleAction (Dt (RNatSort.comp j)).emb (Act j)) y = _
  rw [openedNewCodes_pairFirst_pass Dt L j (RNatSort.comp j)]
  rfl

/-- **The carried fibre of the action of a comparison code cancels its first half-passage** (Lemma 15.17):
`C_h = Σ_k (1 ⊗ conj(S_(kh)) ⊗ 1) Q_kᴴ`, `Q_k` the action of the point `k` in the middle. -/
theorem openedPointAction_carried_cancel
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (j : Fin 2) (h : (Dt (RNatSort.comp j)).code.H) :
    carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inr (RNatSort.comp j))) (fun y => (placeSlice (openedPointAction Dt L Act j) y)ᴴ) h =
      ∑ k, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((codeBlock (A1 j (RNatSort.comp j)) k h).map star ⊗ₖ
        (1 : Matrix Unit Unit ℂ))) * (middleAction (Dt (RNatSort.comp j)).emb (Act j) k)ᴴ :=
  openedNewCodes_carried_cancel Dt L j (RNatSort.comp j) _ _ (openedPointAction_slice_passed Dt L Act j) h

end SymPlGH.Evaluation.Odd.Record
