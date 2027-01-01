module

public import SymPlGH.Evaluation.Odd.Record.CarriedCancel
public import SymPlGH.Evaluation.Odd.Record.PairScalarTrace
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The carried fibres of the opened readers cancel the first passage (Section 15)

Lemmas 15.17 and 15.18 (the pair
`l(s, e) l(s, −e)` of a fused letter; the second half-passage is the mate of the first).

* `slices_passed_of_iso`: any family of slices on the pair is a passed partition `ρ_y = Σ_k Q_k (S_(ky) ⊗ 1)` through an
  isometric first passage, with `Q_k = Σ_y ρ_y (S_(ky)ᴴ ⊗ 1)` (the actions in the middle recovered from the slices).
* `openedNewCodes_pairRest_block`: the block of the rest of the pair of a new code is the conjugate of the block of the
  first half-passage at the exchanged points, `R_(hk) = conj(S_(kh)) ⊗ 1`.
* `openedNewCodes_carried_cancel`: for slices passed through the first half-passage of a new code, the carried fibre
  through the pair is `C_h = Σ_k (1 ⊗ conj(S_(kh)) ⊗ 1) Q_kᴴ`; no commutation and no moves of points are used.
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

section Iso

variable {Y₁ Y₂ H : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype H] [DecidableEq H]

end Iso

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

open scoped Notation.A1

set_option hygiene false in
local notation "A2" j:max t:max => Charged.keptSel period (Dt t).passV (Dt t).passW
  (Charged.chargeOf period (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))))
  (Charged.isKeptD_pairDegV period _)

/-- **The first half-passage of a new code through the pair satisfies the passage laws.** -/
theorem openedNewCodes_pairFirst_laws (j : Fin 2) (t : τ) : FrobPassLaws (Dt t).code (A1 j t) :=
  keptSel_of_forall (FrobPassLaws (Dt t).code) _ _ (Dt t).passV_laws (Dt t).passW_laws _ _

/-- The passage of a new code through the first letter of the pair is its first half-passage. -/
theorem openedNewCodes_pairFirst_pass (j : Fin 2) (t : τ) :
    (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr t) = A1 j t :=
  ((openedNewCodes Dt L).chargedSel_pass_inr
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))
    (Charged.isKeptD_pairDeg period _) t).trans
  (openedNewCodes_passSel Dt L
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))
    (Charged.isKeptD_pairDeg period _) t)

/-- The blocks of a passage followed by the literal exchange with the unit carrier. -/
theorem codeBlock_successive_exchange {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
    (B : Matrix (Y × H) (H × Y) ℂ) (h k : H) :
    codeBlock (successiveCarrierPassage B (coordinateCodeExchange (D := H) (X := Unit))) h k =
      codeBlock B h k ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  rw [ComplexRecordData.codeBlock_successive, Finset.sum_eq_single h]
  · have e : codeBlock (coordinateCodeExchange (D := H) (X := Unit)) h h = 1 :=
      (coordinateCodeExchange_block (X := Unit) h h).trans (ite_eq_left rfl)
    rw [e]
  · intro g _ hg
    have e : codeBlock (coordinateCodeExchange (D := H) (X := Unit)) h g = 0 :=
      (coordinateCodeExchange_block (X := Unit) h g).trans (ite_eq_right (Ne.symm hg))
    rw [e, Matrix.kronecker_zero]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

/-- **The block of the rest of the pair of a new code** (Lemma 15.18): the second half-passage is the mate of the first,
so `R_(hk) = conj(S_(kh)) ⊗ 1`. -/
theorem openedNewCodes_pairRest_block (j : Fin 2) (t : τ) (h k : (Dt t).code.H) :
    codeBlock (successiveCarrierPassage (A2 j t)
        ((FrobCodeFamily.Carrier.unitC (openedNewCodes Dt L).family).pass (Sum.inr t))) h k =
      (codeBlock (A1 j t) k h).map star ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  rw [FrobCodeFamily.Carrier.unitC_pass]
  refine (codeBlock_successive_exchange (A2 j t) h k).trans ?_
  congr 1
  ext y₂ y
  exact keptSel_pairDegV_mate Dt t (decide (j = 1)) y₂ h k y

/-- **The carried fibre through the pair of slices passed through the first half-passage of a new code cancels that
passage** (Lemma 15.17): `C_h = Σ_k (1 ⊗ conj(S_(kh)) ⊗ 1) Q_kᴴ`. -/
theorem openedNewCodes_carried_cancel (j : Fin 2) (t : τ)
    (Q : (Dt t).code.H → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (ρ : (Dt t).code.H → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hρ : ∀ y, ρ y = ∑ k, Q k * (codeBlock (A1 j t) k y ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)))
    (h : (Dt t).code.H) :
    carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr t))
        (fun y => (ρ y)ᴴ) h =
      ∑ k, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((codeBlock (A1 j t) k h).map star ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
        (Q k)ᴴ := by
  rw [openedNewCodes_pairPass_inr Dt L j t]
  refine (carriedFibre_successive_cancel (A1 j t) _ (openedNewCodes_pairFirst_laws Dt j t).coiso Q ρ hρ h).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [openedNewCodes_pairRest_block Dt L j t h k]

end SymPlGH.Evaluation.Odd.Record
