module

public import SymPlGH.Evaluation.Odd.Structure.OuterHostAlgebra
public import SymPlGH.Evaluation.Odd.Structure.OuterChartNatural
public import SymPlGH.Evaluation.Odd.Structure.OuterConjCharts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The S-host carrier `Z_R = D_L ⊗ A_R` and its opening at a support pair (Lemma 15.16)

Lemma 15.16 (`Z_R := G_L(D_L ⊗ A_R)`, and `F(Z_R)` is the sum over the right positions `j` of the `E_(z^R_j)`;
the product `a^(1/2) m` in the chart `G_L`, the old naturality), Theorem 15.11.

* `OddSupportPair.hostFourCycle_of_cyclic`, `OddSupportPair.hostCarrier_of_cyclic`: at a support pair,
  `Z = D_L ⊗ A_R` is a carrier of the
  outer code family whose passages have the carrier row sums, with the product `hostMul` of the chart
  `G_L` natural for both outer codes (from the naturality of the charts: `T = G_Rᴴ G_L`), the chart
  `G_L : Z → End V` a natural isometry, and `O_R` passing its copied point literally; the first form
  adds the naturality of the four-cycle `S = conj(T)` (Lemma 15.16, through the conjugate charts) and of
  `T`.
* `OuterOpening.hostLetter_position`: on every joint old opening, at every passing component, the
  opening `F(Z)` (`naturalLetterData`) has the right positions acting equally on both sides.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.TwoSorted
open scoped Kronecker Classical

namespace OuterOpening

variable {F : CodeFamily Bool} (O : OuterOpening F) {Y : Type} [Fintype Y] [DecidableEq Y]
  (P : F.Carrier Y) {μ : Matrix Y (Y × Y) ℂ} (hS : SpecialDaggerFrobeniusMatrix μ (onesCol Y) 1)
  (hU : ∀ t, CarrierRowUnit (P.pass t)) (hμ : Carrier.Hom (P.tensor P) P μ)
  {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)
  (hp : V * Vᴴ ∈ O.res.refAlg)
  (pass : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass P O.sort O.res.ι)
    (V * Vᴴ))

end OuterOpening

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The S-host carrier at a support pair with its four-cycle** (Lemma 15.16):
the carrier `Z = D_L ⊗ A_R` with the product of the chart `G_L`, the chart, and the naturality of the
four-cycle `S` and of the transition `T` for both outer codes. -/
theorem OddSupportPair.hostFourCycle_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (hadamard : (core D.presentation).IsHadamard) [Nonempty pair.rightSupport] :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    ∃ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (DL : (outerCodeFamily VL VR hL hR).Carrier pair.rightSupport)
      (AR L1 Lv : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      DL.pass true = coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
          (X := pair.rightSupport) ∧
      AR.pass true = carrierPowerPassage P_R 0 ∧
      AR.pass false = carrierPowerPassage Q_R ((period - 1) * 0) ∧
      L1.pass true = carrierPowerPassage P_L 1 ∧
      L1.pass false = carrierPowerPassage Q_L ((period - 1) * 1) ∧
      Lv.pass true = carrierPowerPassage P_L (period - 1) ∧
      Lv.pass false = carrierPowerPassage Q_L ((period - 1) * (period - 1)) ∧
      (∀ t, CarrierRowUnit ((DL.tensor AR).pass t)) ∧
      Carrier.Hom ((DL.tensor AR).tensor (DL.tensor AR)) (DL.tensor AR)
        (hostMul charts.right charts.rightForm hadamard) ∧
      Carrier.Hom (DL.tensor AR) (L1.tensor Lv)
        (outerChartL (core D.presentation) (fineIncidence charts.right)) ∧
      (outerChartL (core D.presentation) (fineIncidence charts.right))ᴴ *
        outerChartL (core D.presentation) (fineIncidence charts.right) = 1 ∧
      (∀ x', passageBlock ((DL.tensor AR).pass true) x' charts.right.referenceClass =
        if x' = charts.right.referenceClass then 1 else 0) ∧
      Carrier.Hom (DL.tensor AR) (AR.tensor DL) (fourCycleS charts.right charts.rightForm hadamard) ∧
      Carrier.Hom (DL.tensor AR) (AR.tensor DL) (transitS charts.right charts.rightForm hadamard) ∧
      DL.pass false = Carrier.restrictPass (carrierPowerPassage Q_L ((period - 1) * 0))
        ((hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / pair.rightSupport.card) ×
          pair.rightSupport) pair.rightSupport ℂ).submatrix charts.right.row (Equiv.refl _)) := by
  intro VR VL P_R P_L Q_L Q_R
  obtain ⟨hL, hR, DL, AR, L1, Lv, -, -, lit, dlf, hM, hU, r0t, r0f, l1t, l1f, lvt, lvf, hGL, hGR, isoL, -,
    hGLc, hGRc, -⟩ := pair.outerConjCharts_of_cyclic C finite charts conj keep roots
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalQR, gramQR⟩ := charts.leftForm.chargedSourceTransport_support hadamard.transpose
  -- the copy laws of `A_R`
  have hMA : ∀ t, CarrierMagic (AR.pass t) := by
    intro t
    cases t
    · rw [r0f, mul_zero]; exact carrierMagic_powerZero _ gramQR
    · rw [r0t]; exact carrierMagic_powerZero _ entR.magic
  have hUA : ∀ t, CarrierRowUnit (AR.pass t) := by
    intro t
    cases t
    · rw [r0f, mul_zero]; exact carrierRowUnit_powerZero _ gramQR
    · rw [r0t]; exact carrierRowUnit_powerZero _ entR.magic
  -- the transition is natural: `T = G_Rᴴ G_L`
  have hT : Carrier.Hom (DL.tensor AR) (AR.tensor DL) (transitS charts.right charts.rightForm hadamard) := by
    rw [transitS_eq]
    exact hGL.comp hGR.adjoint
  have hS : Carrier.Hom (DL.tensor AR) (AR.tensor DL) (fourCycleS charts.right charts.rightForm hadamard) := by
    rw [fourCycleS_eq]
    exact hGLc.comp hGRc.adjoint
  refine ⟨hL, hR, DL, AR, L1, Lv, lit, r0t, r0f, l1t, l1f, lvt, lvf,
    Carrier.carrierRowUnit_tensor DL AR hU hUA, ?_, hGL, isoL, ?_, hS, hT, dlf⟩
  · exact Carrier.hom_openedMul (Carrier.hom_copy_of_carrierMagic DL hM)
      (Carrier.hom_copy_of_carrierMagic AR hMA) hT.adjoint
  · intro x'
    rw [Carrier.passageBlock_tensor_point DL AR true charts.right.referenceClass ?_ ?_ x']
    · rw [r0t, charts.right.carrierPowerPassage_zero_eq_neutral']
      exact (congrArg (fun M => (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ M)
        (entR.transparent x')).trans (by
          by_cases e : x' = charts.right.referenceClass
          · rw [ite_eq_left e]
            split_ifs with h1
            · simp
            · exact absurd e h1
          · rw [ite_eq_right e]
            split_ifs with h1
            · exact absurd h1 e
            · simp)
    · rw [lit]
      exact (coordinateCodeExchange_block (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
        (X := pair.rightSupport) charts.right.referenceClass charts.right.referenceClass).trans
        (ite_eq_left rfl)
    · intro h hh
      rw [lit]
      exact (coordinateCodeExchange_block (D := Fin (Fintype.card (Fin q) / pair.rightSupport.card))
        (X := pair.rightSupport) h charts.right.referenceClass).trans (ite_eq_right hh)

end SymPlGH.Evaluation.Odd
