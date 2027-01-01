module

public import SymPlGH.Evaluation.Odd.Structure.OuterHost

/-!
# The opened neutral algebra `N = F(A_L)` and the left positions in it (Section 44)

Lemma 15.16 (the point of `O_L` passes `A_L` with `p ⊗ v ↦ v ⊗ p`; in the opening the right action of `z^L_l` on
`F(A_L)` uses that passage in the factor of `z^L_l`, so it equals the left action, and `z^L_l` commutes with `N`;
`N := F(A_L)` is a special dagger Frobenius algebra), Theorem 15.11.

`OddSupportPair.neutralCarrier_of_cyclic`: the left carrier at grade zero `A_L` is a COPY carrier of
the outer code family (both passages are neutral powers, whose carrier-indexed blocks are the magic
Gram projections of Theorem 15.11), and `O_L` passes its copied point literally (Theorem 15.11). So
`N = carrierLetterData O.res A_L …` on every joint old opening, and the left positions act equally
on both sides of it (`OuterOpening.letter_position` with `outerPointFlips_of_cyclic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
open scoped Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The neutral algebra `A_L` as a COPY carrier passing the copied point of `O_L` literally**
(Theorem 15.11 and Lemma 15.16). -/
theorem OddSupportPair.neutralCarrier_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (hadamard : (core D.presentation).IsHadamard) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))
      charts.right.chargedPassage
    let Q_L := charts.left.chargedPassage
    ∃ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (AL : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      AL.pass true = carrierPowerPassage P_L 0 ∧
      AL.pass false = carrierPowerPassage Q_L ((period - 1) * 0) ∧
      (∀ t, CarrierMagic (AL.pass t)) ∧ (∀ t, CarrierRowUnit (AL.pass t)) ∧
      passageBlock (AL.pass false) charts.left.referenceClass charts.left.referenceClass = 1 ∧
      ∀ h, h ≠ charts.left.referenceClass →
        passageBlock (AL.pass false) h charts.left.referenceClass = 0 := by
  intro VR VL P_L Q_L
  obtain ⟨hL, hR, -, ⟨AL, l0t, l0f⟩⟩ := pair.outerCarriers_of_cyclic C finite charts conj keep roots 0
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨-, gramPL⟩ := charts.rightForm.chargedSourceTransport_support hadamard
  have hf : AL.pass false = charts.left.neutralPassage := by
    rw [l0f, mul_zero, charts.left.carrierPowerPassage_zero_eq_neutral']
  refine ⟨hL, hR, AL, l0t, l0f, fun t => ?_, fun t => ?_, ?_, fun h hh => ?_⟩
  · cases t
    · rw [l0f, mul_zero]; exact carrierMagic_powerZero _ entL.magic
    · rw [l0t]; exact carrierMagic_powerZero _ gramPL
  · cases t
    · rw [l0f, mul_zero]; exact carrierRowUnit_powerZero _ entL.magic
    · rw [l0t]; exact carrierRowUnit_powerZero _ gramPL
  · rw [hf]
    exact (entL.transparent charts.left.referenceClass).trans (ite_eq_left rfl)
  · rw [hf]
    exact (entL.transparent h).trans (ite_eq_right hh)

end SymPlGH.Evaluation.Odd
