module

public import SymPlGH.Evaluation.Odd.Structure.OuterMirrorFine
public import SymPlGH.Evaluation.Odd.Structure.OuterMirrorCarriers
public import SymPlGH.Evaluation.Odd.Structure.OuterConjCharts
public import SymPlGH.Evaluation.Odd.Structure.OuterHostAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mirror S-host carrier `Z_L = D_R ⊗ A_L` at a support pair (Lemma 15.16)

Lemma 15.16 (the same steps on the other shore: the T-form of Corollary 15.10, the chart
`G_R'(e_μ ⊗ e_x) := b^(1/2) Q'_μ P_x`, the four-cycle `S'` and the self-passage `R_R`, and the source identification of
`W` with `F(V_(R,-1))`).

The mirror shore reads the constructions of the left shore in the T-form, the class numbering of the transposed core
on `T` (`charts.left`), on the right carrier `V_(R,-1)`, which the source identifies with `V`. On `End V_(R,-1)` the
chart of the mirror is the conjugate T-form chart `G'(e_μ ⊗ e_x) = (J_R e_μ · Hᴴ e_x) ⊗ conj (Hᴴ e_x)`, and the roles of
the two T-form passages are exchanged: the product of the host is twisted by the T-form four-cycle and the passage of
the S-host is the T-form transit, the four-cycle of `H^*` (Lemma 15.16).

`OddSupportPair.mirrorHost_of_cyclic`: for the carriers of the shore matrices,
* the coproducts `A_L → Vᵛ ⊗ V`, `A_L → V ⊗ Vᵛ`, the products of `A_R` with `V_(R,1)` and the inverse sources give the
  T-form charts `D_R ⊗ A_L → V_(R,1) ⊗ V_(R,-1)` and the conjugate charts `D_R ⊗ A_L → V_(R,-1) ⊗ V_(R,1)`, natural;
* hence the T-form transit `S'` and four-cycle `T'` of `D_R ⊗ A_L → A_L ⊗ D_R` are natural, the product of the host
  twisted by `T'` is natural, the chart `G'` is an isometry, the host has the carrier row sums, and `O_L` passes its
  copied point literally.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
open scoped Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The mirror S-host carrier** (Lemma 15.16) `D_R ⊗ A_L` with the product twisted by the T-form four-cycle, the
conjugate T-form chart `G' : D_R ⊗ A_L → V_(R,-1) ⊗ V_(R,1)` (an isometry), the point of `O_L` passed literally, the
T-form transit `S'` and four-cycle `T'`, and the T-form chart `D_R ⊗ A_L → V_(R,1) ⊗ V_(R,-1)`, natural for both outer
codes. -/
theorem OddSupportPair.mirrorHost_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (hadamard : (core D.presentation).IsHadamard) [Nonempty pair.leftSupport] :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    ∀ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (DR : (outerCodeFamily VL VR hL hR).Carrier pair.leftSupport)
      (AR AL L1 Lv R1 Rv : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      DR.pass false = coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.leftSupport.card))
        (X := pair.leftSupport) →
      (∀ t, CarrierMagic (DR.pass t)) → (∀ t, CarrierRowUnit (DR.pass t)) →
      Carrier.Hom DR AR (fineIncidence charts.left) →
      AR.pass true = carrierPowerPassage P_R 0 →
      AR.pass false = carrierPowerPassage Q_R ((period - 1) * 0) →
      AL.pass true = carrierPowerPassage P_L 0 →
      AL.pass false = carrierPowerPassage Q_L ((period - 1) * 0) →
      L1.pass true = carrierPowerPassage P_L 1 →
      L1.pass false = carrierPowerPassage Q_L ((period - 1) * 1) →
      Lv.pass true = carrierPowerPassage P_L (period - 1) →
      Lv.pass false = carrierPowerPassage Q_L ((period - 1) * (period - 1)) →
      R1.pass true = carrierPowerPassage P_R 1 →
      R1.pass false = carrierPowerPassage Q_R ((period - 1) * 1) →
      Rv.pass true = carrierPowerPassage P_R (period - 1) →
      Rv.pass false = carrierPowerPassage Q_R ((period - 1) * (period - 1)) →
      Carrier.Hom R1 L1 (core D.presentation) → Carrier.Hom Rv Lv ((core D.presentation).map star) →
      Carrier.Hom (AR.tensor R1) R1 (coordinateCopy (C := Fin q))ᴴ →
      Carrier.Hom (R1.tensor AR) R1 (coordinateCopy (C := Fin q))ᴴ →
      (∀ t, CarrierRowUnit ((DR.tensor AL).pass t)) ∧
      Carrier.Hom ((DR.tensor AL).tensor (DR.tensor AL)) (DR.tensor AL)
        (Structure.openedMul (coordinateCopy (C := pair.leftSupport))ᴴ
          (fourCycleS charts.left charts.leftForm hadamard.transpose)ᴴ (coordinateCopy (C := Fin q))ᴴ) ∧
      Carrier.Hom (DR.tensor AL) (R1.tensor Rv) (outerChartL (core D.presentation)ᴴ (fineIncidence charts.left)) ∧
      (outerChartL (core D.presentation)ᴴ (fineIncidence charts.left))ᴴ *
        outerChartL (core D.presentation)ᴴ (fineIncidence charts.left) = 1 ∧
      (∀ x', passageBlock ((DR.tensor AL).pass false) x' charts.left.referenceClass =
        if x' = charts.left.referenceClass then 1 else 0) ∧
      Carrier.Hom (DR.tensor AL) (AL.tensor DR) (transitS charts.left charts.leftForm hadamard.transpose) ∧
      Carrier.Hom (DR.tensor AL) (AL.tensor DR) (fourCycleS charts.left charts.leftForm hadamard.transpose) ∧
      Carrier.Hom (DR.tensor AL) (Rv.tensor R1) (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left)) := by
  intro VR VL P_R P_L Q_L Q_R hL hR DR AR AL L1 Lv R1 Rv drf drM drU hJ art arf alt alf l1t l1f lvt lvf r1t r1f
    rvt rvf hW1 hWv actL actR
  have pos := C.entryPositive
  obtain ⟨entR, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨lawsPR, lawsQL, lawsPL, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support hadamard
  obtain ⟨normalQR, gramQR⟩ := charts.leftForm.chargedSourceTransport_support hadamard.transpose
  -- the COPY laws of `A_L`
  have alM : ∀ t, CarrierMagic (AL.pass t) := by
    intro t
    cases t
    · rw [alf, mul_zero]; exact carrierMagic_powerZero _ entL.magic
    · rw [alt]; exact carrierMagic_powerZero _ gramPL
  have alU : ∀ t, CarrierRowUnit (AL.pass t) := by
    intro t
    cases t
    · rw [alf, mul_zero]; exact carrierRowUnit_powerZero _ entL.magic
    · rw [alt]; exact carrierRowUnit_powerZero _ gramPL
  -- the grades modulo the period
  have modR : (period - 1 + 1) % period = 0 % period := by
    rw [Nat.sub_add_cancel pos, Nat.mod_self, Nat.zero_mod]
  have modR' : (1 + (period - 1)) % period = 0 % period := by
    rw [Nat.add_sub_cancel' pos, Nat.mod_self, Nat.zero_mod]
  have modL : ((period - 1) * (period - 1) + (period - 1) * 1) % period =
      ((period - 1) * 0) % period := by
    rw [← Nat.mul_add, Nat.sub_add_cancel pos, mul_zero, Nat.mul_mod_left, Nat.zero_mod]
  have modL' : ((period - 1) * 1 + (period - 1) * (period - 1)) % period =
      ((period - 1) * 0) % period := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' pos, mul_zero, Nat.mul_mod_left, Nat.zero_mod]
  -- the coproducts `A_L → Vᵛ ⊗ V` and `A_L → V ⊗ Vᵛ`
  have hΔ : Carrier.Hom AL (Lv.tensor L1) (coordinateCopy (C := Fin q)) := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, lvf, l1f, alf]
      have e := carrierPowerPassage_copyCoproduct Q_L entL.normal entL.magic
        ((period - 1) * (period - 1)) ((period - 1) * 1)
      dsimp only at e
      rw [lawsQL.power_mod modL] at e
      exact e
    · rw [Carrier.tensor_pass, lvt, l1t, alt]
      have e := carrierPowerPassage_copyCoproduct P_L normalPL gramPL (period - 1) 1
      dsimp only at e
      rw [lawsPL.power_mod modR] at e
      exact e
  have hΔ' : Carrier.Hom AL (L1.tensor Lv) (coordinateCopy (C := Fin q)) := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, lvf, l1f, alf]
      have e := carrierPowerPassage_copyCoproduct Q_L entL.normal entL.magic ((period - 1) * 1)
        ((period - 1) * (period - 1))
      dsimp only at e
      rw [lawsQL.power_mod modL'] at e
      exact e
    · rw [Carrier.tensor_pass, lvt, l1t, alt]
      have e := carrierPowerPassage_copyCoproduct P_L normalPL gramPL 1 (period - 1)
      dsimp only at e
      rw [lawsPL.power_mod modR'] at e
      exact e
  -- the products of `A_R` with `V_(R,1)` on both sides
  have μv : Carrier.Hom (AR.tensor Rv) Rv (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, arf, rvf]
      have e := carrierPowerPassage_copyProduct Q_R normalQR gramQR ((period - 1) * 0)
        ((period - 1) * (period - 1))
      dsimp only at e
      rw [show (period - 1) * 0 + (period - 1) * (period - 1) = (period - 1) * (period - 1) by ring] at e
      exact e
    · rw [Carrier.tensor_pass, art, rvt]
      have e := carrierPowerPassage_copyProduct P_R entR.normal entR.magic 0 (period - 1)
      dsimp only at e
      rw [zero_add] at e
      exact e
  have μv' : Carrier.Hom (Rv.tensor AR) Rv (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, arf, rvf]
      have e := carrierPowerPassage_copyProduct Q_R normalQR gramQR ((period - 1) * (period - 1))
        ((period - 1) * 0)
      dsimp only at e
      rw [show (period - 1) * (period - 1) + (period - 1) * 0 = (period - 1) * (period - 1) by ring] at e
      exact e
    · rw [Carrier.tensor_pass, art, rvt]
      have e := carrierPowerPassage_copyProduct P_R entR.normal entR.magic (period - 1) 0
      dsimp only at e
      rw [add_zero] at e
      exact e
  -- the inverse sources `Hᴴ : V → V_(R,-1)` and `Hᵀ : Vᵛ → V_(R,1)`
  have hW1a : Carrier.Hom L1 R1 (core D.presentation)ᴴ := hW1.adjoint
  have hWva : Carrier.Hom Lv Rv (core D.presentation)ᵀ := by
    have h := hWv.adjoint
    rwa [show ((core D.presentation).map star)ᴴ = (core D.presentation)ᵀ by ext i j; simp] at h
  -- the T-form charts into `V_(R,1) ⊗ V_(R,-1)`
  have hK : Carrier.Hom AL (Rv.tensor R1)
      (((core D.presentation)ᵀ ⊗ₖ ((core D.presentation)ᵀ).map star) * coordinateCopy (C := Fin q)) :=
    Carrier.Hom.comp hΔ (Carrier.Hom.kron hWva hW1a)
  have hGTL : Carrier.Hom (DR.tensor AL) (Rv.tensor R1)
      (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left)) := by
    rw [outerChartL_eq]
    exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron hJ hK)
      (Carrier.Hom.assoc AR Rv R1)) (Carrier.Hom.kron μv (Carrier.Hom.id R1)))
  have hGTR : Carrier.Hom (AL.tensor DR) (Rv.tensor R1)
      (outerChartR (core D.presentation)ᵀ (fineIncidence charts.left)) := by
    rw [outerChartR_eq]
    exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron hK hJ)
      (Carrier.Hom.assoc Rv R1 AR).adjoint) (Carrier.Hom.kron (Carrier.Hom.id Rv) actR))
  -- the conjugate T-form charts into `V_(R,-1) ⊗ V_(R,1)`
  have hK' : Carrier.Hom AL (R1.tensor Rv)
      (((core D.presentation)ᴴ ⊗ₖ ((core D.presentation)ᴴ).map star) * coordinateCopy (C := Fin q)) := by
    rw [show ((core D.presentation)ᴴ).map star = (core D.presentation)ᵀ by ext i j; simp]
    exact Carrier.Hom.comp hΔ' (Carrier.Hom.kron hW1a hWva)
  have hG'L : Carrier.Hom (DR.tensor AL) (R1.tensor Rv)
      (outerChartL (core D.presentation)ᴴ (fineIncidence charts.left)) := by
    rw [outerChartL_eq]
    exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron hJ hK')
      (Carrier.Hom.assoc AR R1 Rv)) (Carrier.Hom.kron actL (Carrier.Hom.id Rv)))
  have hG'R : Carrier.Hom (AL.tensor DR) (R1.tensor Rv)
      (outerChartR (core D.presentation)ᴴ (fineIncidence charts.left)) := by
    rw [outerChartR_eq]
    exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron hK' hJ)
      (Carrier.Hom.assoc R1 Rv AR).adjoint) (Carrier.Hom.kron (Carrier.Hom.id R1) μv'))
  -- the transit `S'` (the four-cycle of `H^*`) and the four-cycle `T'` of the T-form
  have hS : Carrier.Hom (DR.tensor AL) (AL.tensor DR) (transitS charts.left charts.leftForm hadamard.transpose) := by
    rw [transitS_eq]
    exact hGTL.comp hGTR.adjoint
  have hT : Carrier.Hom (DR.tensor AL) (AL.tensor DR)
      (fourCycleS charts.left charts.leftForm hadamard.transpose) := by
    rw [fourCycleS_eq]
    exact hG'L.comp hG'R.adjoint
  refine ⟨Carrier.carrierRowUnit_tensor DR AL drU alU,
    Carrier.hom_openedMul (Carrier.hom_copy_of_carrierMagic DR drM) (Carrier.hom_copy_of_carrierMagic AL alM)
      hT.adjoint, hG'L, outerChartL_isometry hadamard.conjTranspose (fineIncidence_isometry charts.left), ?_,
    hS, hT, hGTL⟩
  intro x'
  rw [Carrier.passageBlock_tensor_point DR AL false charts.left.referenceClass ?_ ?_ x']
  · rw [alf, mul_zero, charts.left.carrierPowerPassage_zero_eq_neutral']
    exact (congrArg (fun M => (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ M)
      (entL.transparent x')).trans (by
        by_cases e : x' = charts.left.referenceClass
        · rw [ite_eq_left e]
          split_ifs with h1
          · simp
          · exact absurd e h1
        · rw [ite_eq_right e]
          split_ifs with h1
          · exact absurd h1 e
          · simp)
  · rw [drf]
    exact (coordinateCodeExchange_block (D := Fin (Fintype.card (Fin q) / pair.leftSupport.card))
      (X := pair.leftSupport) charts.left.referenceClass charts.left.referenceClass).trans (ite_eq_left rfl)
  · intro h hh
    rw [drf]
    exact (coordinateCodeExchange_block (D := Fin (Fintype.card (Fin q) / pair.leftSupport.card))
      (X := pair.leftSupport) h charts.left.referenceClass).trans (ite_eq_right hh)

end SymPlGH.Evaluation.Odd
