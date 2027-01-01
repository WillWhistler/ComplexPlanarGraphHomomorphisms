module

public import SymPlGH.Evaluation.Odd.Structure.OuterChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The S-host charts at a support pair (Lemma 15.16)

Lemma 15.16 (`G_L` and `G_R` are actual), Theorem 15.11.

`OddSupportPair.outerConjCharts_of_cyclic`: at a support pair of a cyclic datum, with `D_L` the fine
carrier, `A_R` the right carrier at grade `0`, `V` and `Vᵛ` the left carriers at grades `1` and
`N − 1`, the charts `G_L : D_L ⊗ A_R → V ⊗ Vᵛ` and `G_R : A_R ⊗ D_L → V ⊗ Vᵛ` are natural
isometries for both outer codes, and so are their conjugates `G'_L : D_L ⊗ A_R → Vᵛ ⊗ V` and
`G'_R : A_R ⊗ D_L → Vᵛ ⊗ V` (the source `conj H` in place of `H`, the grades `N − 1` and `1` exchanged;
Lemma 15.16). `OddSupportPair.outerCharts_of_cyclic` is the statement for `G_L` and `G_R`.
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

/-- **The charts of the S-host and their conjugates are natural isometries** for both
outer codes (Lemma 15.16). -/
theorem OddSupportPair.outerConjCharts_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    let fine := (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / pair.rightSupport.card) × pair.rightSupport)
        pair.rightSupport ℂ).submatrix charts.right.row (Equiv.refl _)
    ∃ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (DL : (outerCodeFamily VL VR hL hR).Carrier pair.rightSupport)
      (AR L1 Lv R1 Rv : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      DL.pass true = coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
          (X := pair.rightSupport) ∧
      DL.pass false = Carrier.restrictPass (carrierPowerPassage Q_L ((period - 1) * 0)) fine ∧
      (∀ t, CarrierMagic (DL.pass t)) ∧ (∀ t, CarrierRowUnit (DL.pass t)) ∧
      AR.pass true = carrierPowerPassage P_R 0 ∧
      AR.pass false = carrierPowerPassage Q_R ((period - 1) * 0) ∧
      L1.pass true = carrierPowerPassage P_L 1 ∧
      L1.pass false = carrierPowerPassage Q_L ((period - 1) * 1) ∧
      Lv.pass true = carrierPowerPassage P_L (period - 1) ∧
      Lv.pass false = carrierPowerPassage Q_L ((period - 1) * (period - 1)) ∧
      Carrier.Hom (DL.tensor AR) (L1.tensor Lv) (outerChartL (core D.presentation) fine) ∧
      Carrier.Hom (AR.tensor DL) (L1.tensor Lv) (outerChartR (core D.presentation) fine) ∧
      (outerChartL (core D.presentation) fine)ᴴ * outerChartL (core D.presentation) fine = 1 ∧
      (outerChartR (core D.presentation) fine)ᴴ * outerChartR (core D.presentation) fine = 1 ∧
      Carrier.Hom (DL.tensor AR) (Lv.tensor L1) (outerChartL ((core D.presentation).map star) fine) ∧
      Carrier.Hom (AR.tensor DL) (Lv.tensor L1) (outerChartR ((core D.presentation).map star) fine) ∧
      R1.pass true = carrierPowerPassage P_R 1 ∧ R1.pass false = carrierPowerPassage Q_R ((period - 1) * 1) ∧
      Rv.pass true = carrierPowerPassage P_R (period - 1) ∧
      Rv.pass false = carrierPowerPassage Q_R ((period - 1) * (period - 1)) ∧
      Carrier.Hom R1 L1 (core D.presentation) ∧ Carrier.Hom Rv Lv ((core D.presentation).map star) ∧
      Carrier.Hom AR (R1.tensor Rv) (coordinateCopy (C := Fin q)) ∧
      Carrier.Hom AR (Rv.tensor R1) (coordinateCopy (C := Fin q)) ∧
      Carrier.Hom (AR.tensor Rv) Rv (coordinateCopy (C := Fin q))ᴴ := by
  intro VR VL P_R P_L Q_L Q_R fine
  obtain ⟨a₀, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a₀.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  have pos := C.entryPositive
  obtain ⟨hL, hR, AL, iso, inv, h1, h2, litR⟩ :=
    pair.fineCarrier_of_cyclic C finite charts conj keep roots
  obtain ⟨hL0, hR0, ⟨AR, r0t, r0f⟩, -⟩ := pair.outerCarriers_of_cyclic C finite charts conj keep roots 0
  obtain ⟨hL1, hR1, ⟨R1, r1t, r1f⟩, ⟨L1, l1t, l1f⟩⟩ :=
    pair.outerCarriers_of_cyclic C finite charts conj keep roots 1
  obtain ⟨hLv, hRv, ⟨Rv, rvt, rvf⟩, ⟨Lv, lvt, lvf⟩⟩ :=
    pair.outerCarriers_of_cyclic C finite charts conj keep roots (period - 1)
  obtain ⟨entR, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨lawsPR, -, -, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support hadamard
  obtain ⟨normalQR, gramQR⟩ := charts.leftForm.chargedSourceTransport_support hadamard.transpose
  have card : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp; omega)
  have hf : fine = classIndicator (fun x => (charts.right.row x).2)
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card))) :=
    fine_eq_classIndicator _
  -- the inclusion of `D_L` and the copy laws of `D_L`
  have hJ : Carrier.Hom (AL.restrict fine iso inv) AL fine := Carrier.Hom.restrict AL fine iso inv
  have hM : ∀ t, CarrierMagic ((AL.restrict fine iso inv).pass t) := by
    intro t
    cases t
    · change CarrierMagic (Carrier.restrictPass (AL.pass false) fine)
      have iso' : fineᴴ * fine = 1 := iso
      have inv' : ∀ a b, passageBlock (carrierPowerPassage Q_L 0) a b * fine =
          fine * (fineᴴ * passageBlock (carrierPowerPassage Q_L 0) a b * fine) := by
        intro a b
        have e := inv false a b
        rw [h2, mul_zero] at e
        exact e
      rw [h2, mul_zero]
      rw [hf] at iso' inv' ⊢
      exact carrierMagic_restrictPass (carrierMagic_powerZero _ entL.magic) iso' inv'
    · rw [litR]; exact carrierMagic_literal
  have hU : ∀ t, CarrierRowUnit ((AL.restrict fine iso inv).pass t) := by
    intro t
    cases t
    · change CarrierRowUnit (Carrier.restrictPass (AL.pass false) fine)
      have iso' : fineᴴ * fine = 1 := iso
      rw [h2, mul_zero]
      rw [hf] at iso' ⊢
      exact carrierRowUnit_restrictPass (carrierRowUnit_powerZero _ entL.magic) iso'
    · rw [litR]; exact carrierRowUnit_literal
  -- the pointwise products `A_L ⊗ V → V` and `Vᵛ ⊗ A_L → Vᵛ`
  have hμ : Carrier.Hom (AL.tensor L1) L1 (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, h2, l1f]
      have e := carrierPowerPassage_copyProduct Q_L entL.normal entL.magic ((period - 1) * 0)
        ((period - 1) * 1)
      dsimp only at e
      rw [show (period - 1) * 0 + (period - 1) * 1 = (period - 1) * 1 by ring] at e
      exact e
    · rw [Carrier.tensor_pass, h1, l1t]
      have e := carrierPowerPassage_copyProduct P_L normalPL gramPL 0 1
      dsimp only at e
      rw [zero_add] at e
      exact e
  have hμ' : Carrier.Hom (Lv.tensor AL) Lv (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, h2, lvf]
      have e := carrierPowerPassage_copyProduct Q_L entL.normal entL.magic
        ((period - 1) * (period - 1)) ((period - 1) * 0)
      dsimp only at e
      rw [show (period - 1) * (period - 1) + (period - 1) * 0 = (period - 1) * (period - 1) by ring]
        at e
      exact e
    · rw [Carrier.tensor_pass, h1, lvt]
      have e := carrierPowerPassage_copyProduct P_L normalPL gramPL (period - 1) 0
      dsimp only at e
      rw [add_zero] at e
      exact e
  -- the coproduct `A_R → V_(R,1) ⊗ V_(R,N−1)`
  have hΔ : Carrier.Hom AR (R1.tensor Rv) (coordinateCopy (C := Fin q)) := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, r1f, rvf, r0f]
      have e := carrierPowerPassage_copyCoproduct Q_R normalQR gramQR ((period - 1) * 1)
        ((period - 1) * (period - 1))
      dsimp only at e
      rw [lawsQR.power_mod (n := (period - 1) * 1 + (period - 1) * (period - 1))
        (m := (period - 1) * 0) (by
          rw [← Nat.mul_add, Nat.add_sub_cancel' pos, mul_zero, Nat.mul_mod_left, Nat.zero_mod])] at e
      exact e
    · rw [Carrier.tensor_pass, r1t, rvt, r0t]
      have e := carrierPowerPassage_copyCoproduct P_R entR.normal entR.magic 1 (period - 1)
      dsimp only at e
      rw [lawsPR.power_mod (n := 1 + (period - 1)) (m := 0)
        (by rw [Nat.add_sub_cancel' pos, Nat.mod_self, Nat.zero_mod])] at e
      exact e
  -- the source `H` at grade `1` and its conjugate at grade `N − 1`
  have hW1 : Carrier.Hom R1 L1 (core D.presentation) := by
    intro s
    cases s
    · intro a b
      have e := entL.source ((period - 1) * 1)
      rw [mul_one, core_transpose_map_pow_pred C hadamard] at e
      have blocks := (matrixCarrierNaturality_iff_block _ _ _).mp e
      rw [l1f, r1f, mul_one]
      exact Carrier.Hom.blocks_inverse blocks (core D.presentation) _ card
        hadamard.mul_conjTranspose hadamard.conjTranspose_mul a b
    · intro a b
      have e := entR.source 1
      have one : (core D.presentation).map (· ^ 1) = core D.presentation := by ext i j; simp
      rw [one] at e
      rw [l1t, r1t]
      exact (matrixCarrierNaturality_iff_block _ _ _).mp e a b
  have hWv : Carrier.Hom Rv Lv ((core D.presentation).map star) := by
    intro s
    cases s
    · intro a b
      have e := entL.source ((period - 1) * (period - 1))
      rw [core_transpose_map_pow_sq_pred C] at e
      have blocks := (matrixCarrierNaturality_iff_block _ _ _).mp e
      rw [lvf, rvf]
      exact Carrier.Hom.blocks_inverse blocks _ _ card (conj_mul_transpose_of_hadamard hadamard).1
        (conj_mul_transpose_of_hadamard hadamard).2 a b
    · intro a b
      have e := entR.source (period - 1)
      rw [core_map_pow_pred C hadamard] at e
      rw [lvt, rvt]
      exact (matrixCarrierNaturality_iff_block _ _ _).mp e a b
  -- the pointwise products `A_L ⊗ Vᵛ → Vᵛ` and `V ⊗ A_L → V`
  have hμc : Carrier.Hom (AL.tensor Lv) Lv (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, h2, lvf]
      have e := carrierPowerPassage_copyProduct Q_L entL.normal entL.magic ((period - 1) * 0)
        ((period - 1) * (period - 1))
      dsimp only at e
      rw [show (period - 1) * 0 + (period - 1) * (period - 1) = (period - 1) * (period - 1) by ring]
        at e
      exact e
    · rw [Carrier.tensor_pass, h1, lvt]
      have e := carrierPowerPassage_copyProduct P_L normalPL gramPL 0 (period - 1)
      dsimp only at e
      rw [zero_add] at e
      exact e
  have hμc' : Carrier.Hom (L1.tensor AL) L1 (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, h2, l1f]
      have e := carrierPowerPassage_copyProduct Q_L entL.normal entL.magic ((period - 1) * 1)
        ((period - 1) * 0)
      dsimp only at e
      rw [show (period - 1) * 1 + (period - 1) * 0 = (period - 1) * 1 by ring] at e
      exact e
    · rw [Carrier.tensor_pass, h1, l1t]
      have e := carrierPowerPassage_copyProduct P_L normalPL gramPL 1 0
      dsimp only at e
      rw [add_zero] at e
      exact e
  -- the coproduct `A_R → V_(R,N−1) ⊗ V_(R,1)`
  have hΔc : Carrier.Hom AR (Rv.tensor R1) (coordinateCopy (C := Fin q)) := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, r1f, rvf, r0f]
      have e := carrierPowerPassage_copyCoproduct Q_R normalQR gramQR ((period - 1) * (period - 1))
        ((period - 1) * 1)
      dsimp only at e
      rw [lawsQR.power_mod (n := (period - 1) * (period - 1) + (period - 1) * 1)
        (m := (period - 1) * 0) (by
          rw [← Nat.mul_add, Nat.sub_add_cancel pos, mul_zero, Nat.mul_mod_left, Nat.zero_mod])] at e
      exact e
    · rw [Carrier.tensor_pass, r1t, rvt, r0t]
      have e := carrierPowerPassage_copyCoproduct P_R entR.normal entR.magic (period - 1) 1
      dsimp only at e
      rw [lawsPR.power_mod (n := (period - 1) + 1) (m := 0)
        (by rw [Nat.sub_add_cancel pos, Nat.mod_self, Nat.zero_mod])] at e
      exact e
  -- the pointwise product `A_R ⊗ V_(R,N−1) → V_(R,N−1)`
  have hμR : Carrier.Hom (AR.tensor Rv) Rv (coordinateCopy (C := Fin q))ᴴ := by
    apply Carrier.hom_of_pass
    intro s
    cases s
    · rw [Carrier.tensor_pass, r0f, rvf]
      have e := carrierPowerPassage_copyProduct Q_R normalQR gramQR ((period - 1) * 0)
        ((period - 1) * (period - 1))
      dsimp only at e
      rw [show (period - 1) * 0 + (period - 1) * (period - 1) = (period - 1) * (period - 1) by ring]
        at e
      exact e
    · rw [Carrier.tensor_pass, r0t, rvt]
      have e := carrierPowerPassage_copyProduct P_R entR.normal entR.magic 0 (period - 1)
      dsimp only at e
      rw [zero_add] at e
      exact e
  have hK := Carrier.Hom.comp hΔ (Carrier.Hom.kron hW1 hWv)
  have hKc := Carrier.Hom.comp hΔc (Carrier.Hom.kron hWv hW1)
  have star_star_core : ((core D.presentation).map star).map star = core D.presentation := by
    ext i j; simp
  have dlf : (AL.restrict fine iso inv).pass false =
      Carrier.restrictPass (carrierPowerPassage Q_L ((period - 1) * 0)) fine := by
    rw [Carrier.restrict_pass, h2]
    rfl
  refine ⟨hL, hR, AL.restrict fine iso inv, AR, L1, Lv, R1, Rv, litR, dlf, hM, hU, r0t, r0f, l1t, l1f,
    lvt, lvf, ?_, ?_, outerChartL_isometry hadamard iso, outerChartR_isometry hadamard iso, ?_, ?_,
    r1t, r1f, rvt, rvf, hW1, hWv, hΔ, hΔc, hμR⟩
  · rw [outerChartL_eq]
    exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron hJ hK)
      (Carrier.Hom.assoc AL L1 Lv)) (Carrier.Hom.kron hμ (Carrier.Hom.id Lv)))
  · rw [outerChartR_eq]
    exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron hK hJ)
      (Carrier.Hom.assoc L1 Lv AL).adjoint) (Carrier.Hom.kron (Carrier.Hom.id L1) hμ'))
  · rw [outerChartL_eq, star_star_core]
    exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron hJ hKc)
      (Carrier.Hom.assoc AL Lv L1)) (Carrier.Hom.kron hμc (Carrier.Hom.id L1)))
  · rw [outerChartR_eq, star_star_core]
    exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron hKc hJ)
      (Carrier.Hom.assoc Lv L1 AL).adjoint) (Carrier.Hom.kron (Carrier.Hom.id Lv) hμc'))

end SymPlGH.Evaluation.Odd
