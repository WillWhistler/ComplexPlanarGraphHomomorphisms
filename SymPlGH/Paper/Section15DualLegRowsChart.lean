module

public import SymPlGH.Evaluation.Odd.Structure.ShoreMatrices
public import SymPlGH.Evaluation.Odd.Structure.OuterChartMul
public import SymPlGH.Evaluation.Odd.Structure.OuterChartUnit

/-!
# Lemma 15.17(a): the conjugate chart of the host `Z = D_L ⊗ A_R` into `Vᵛ ⊗ V`

With the dual leg in the place of the leg (the second structure of piece labels `J′`), the doubled wire of the
leg is `Vᵛ V`, and the host `Z = D_L ⊗ A_R` of Lemma 15.16 is read through the conjugate of the chart `G_L`:
`G'_L(e_μ ⊗ e_x) = (J_L e_μ · conj(H) e_x) ⊗ H e_x`, the chart with the source `conj H` in the place of `H`
(the fine indicator is real). It is built from the coproduct `A_R → V_(R,1) ⊗ V_(R,-1)`, the sources
`conj H : V_(R,1) → Vᵛ` and `H : V_(R,-1) → V`, the fine incidence `J_L : D_L → A_L` and the pointwise product of
`A_L` with `Vᵛ`, each natural for both outer codes. So `G'_L` is a natural isometry, and so is the conjugate right
chart `G'_R : A_R ⊗ D_L → Vᵛ ⊗ V`; the four-cycle is `S = G'_R^* G'_L` (Lemma 15.16).

Composition in `End(Vᵛ)` read through `G'_L` is the product of the host twisted by the four-cycle in the place of
the transit, `m'_Z = (μ_(D_L) ⊗ μ_(A_R))(I ⊗ S^* ⊗ I)`, the conjugate of `m_Z`; it is natural for both outer codes,
and `G'_L` sends the unit of `Z` to the same multiple of the identity as `G_L`.

* `chartT_hom`, `chartT_iso`, `chartRT_hom`, `chartRT_iso`, `chartT_eq_map_star`, `fourCycleS_eq_chartT`;
* `hostMulT`, `hostMulT_eq_map_star`, `hostMulT_hom`, `chartT_mul_hostMulT`, `chartT_mul_onesCol`.

Paper: Lemma 15.17(a); Lemma 15.16.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

namespace OddSupportPair.ShoreMatrices

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The pointwise product of `A_L` with `Vᵛ`** (Theorem 15.11). -/
theorem leftActLv_hom : Carrier.Hom (M.AL.tensor M.Lv) M.Lv (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support M.hadamard
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.AL_false, M.Lv_false]
    have e := carrierPowerPassage_copyProduct charts.left.chargedPassage entL.normal entL.magic ((period - 1) * 0)
      ((period - 1) * (period - 1))
    dsimp only at e
    rw [show (period - 1) * 0 + (period - 1) * (period - 1) = (period - 1) * (period - 1) by ring] at e
    exact e
  · rw [Carrier.tensor_pass, M.AL_true, M.Lv_true]
    have e := carrierPowerPassage_copyProduct (transportCodePassage
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage) normalPL gramPL
      0 (period - 1)
    dsimp only at e
    rw [zero_add] at e
    exact e

/-- **The conjugate chart `G'_L : D_L ⊗ A_R → Vᵛ ⊗ V`** (Lemma 15.17(a)) is natural for both outer codes. -/
theorem chartT_hom : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
    (outerChartL ((core D.presentation).map star) (fineIncidence charts.right)) := by
  have hKc := Carrier.Hom.comp M.copyRvR1_hom (Carrier.Hom.kron M.srcRv_hom M.srcR1_hom)
  have star_star_core : ((core D.presentation).map star).map star = core D.presentation := by
    ext i j; simp
  rw [outerChartL_eq, star_star_core]
  exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron M.fine_hom hKc)
    (Carrier.Hom.assoc M.AL M.Lv M.L1)) (Carrier.Hom.kron M.leftActLv_hom (Carrier.Hom.id M.L1)))

/-- **The conjugate right chart `G'_R : A_R ⊗ D_L → Vᵛ ⊗ V`** is natural for both outer codes. -/
theorem chartRT_hom : Carrier.Hom (M.AR.tensor M.DL) (M.Lv.tensor M.L1)
    (outerChartR ((core D.presentation).map star) (fineIncidence charts.right)) := by
  have hKc := Carrier.Hom.comp M.copyRvR1_hom (Carrier.Hom.kron M.srcRv_hom M.srcR1_hom)
  have star_star_core : ((core D.presentation).map star).map star = core D.presentation := by
    ext i j; simp
  rw [outerChartR_eq, star_star_core]
  exact Carrier.Hom.smul _ (Carrier.Hom.comp (Carrier.Hom.comp (Carrier.Hom.kron hKc M.fine_hom)
    (Carrier.Hom.assoc M.Lv M.L1 M.AL).adjoint) (Carrier.Hom.kron (Carrier.Hom.id M.Lv) M.rightAct_hom))

/-- The conjugate chart is the entrywise conjugate of `G_L`. -/
theorem chartT_eq_map_star :
    outerChartL ((core D.presentation).map star) (fineIncidence charts.right) =
      (outerChartL (core D.presentation) (fineIncidence charts.right)).map star := by
  exact (outerChartL_map_star _ _ (fineIncidence_real charts.right)).symm

include M in
/-- **The conjugate chart is an isometry.** -/
theorem chartT_iso :
    (outerChartL ((core D.presentation).map star) (fineIncidence charts.right))ᴴ *
      outerChartL ((core D.presentation).map star) (fineIncidence charts.right) = 1 := by
  rw [chartT_eq_map_star, ← starMap_conjTranspose, ← starMap_mul, M.chart_iso]
  exact Matrix.map_one _ (star_zero ℂ) (star_one ℂ)

include M in
/-- **The conjugate right chart is an isometry.** -/
theorem chartRT_iso :
    (outerChartR ((core D.presentation).map star) (fineIncidence charts.right))ᴴ *
      outerChartR ((core D.presentation).map star) (fineIncidence charts.right) = 1 := by
  rw [← outerChartR_map_star _ _ (fineIncidence_real charts.right), ← starMap_conjTranspose, ← starMap_mul,
    outerChartR_isometry M.hadamard (fineIncidence_isometry charts.right)]
  exact Matrix.map_one _ (star_zero ℂ) (star_one ℂ)

/-- **The four-cycle through the conjugate charts**: `S = G'_R^* G'_L` (Lemma 15.16). -/
theorem fourCycleS_eq_chartT :
    fourCycleS charts.right charts.rightForm M.hadamard =
      (outerChartR ((core D.presentation).map star) (fineIncidence charts.right))ᴴ *
        outerChartL ((core D.presentation).map star) (fineIncidence charts.right) := by
  exact fourCycleS_eq charts.right charts.rightForm M.hadamard

/-- **The product of the host in the conjugate chart**: `(μ_(D_L) ⊗ μ_(A_R))(I ⊗ S^* ⊗ I)`. -/
def hostMulT : Matrix (pair.rightSupport × Fin q) ((pair.rightSupport × Fin q) × (pair.rightSupport × Fin q)) ℂ :=
  Structure.openedMul (coordinateCopy (C := pair.rightSupport))ᴴ
    (fourCycleS charts.right charts.rightForm M.hadamard)ᴴ (coordinateCopy (C := Fin q))ᴴ

/-- The product of the host in the conjugate chart is the conjugate of the product in `G_L`. -/
theorem hostMulT_eq_map_star :
    M.hostMulT = (hostMul charts.right charts.rightForm M.hadamard).map star := by
  ext p r
  simp only [hostMulT, hostMul, Structure.openedMul, Matrix.map_apply, Matrix.of_apply, star_sum, star_mul',
    conjTranspose_apply, fourCycleS, star_star, coordinateCopy, apply_ite star, star_one, star_zero]

/-- **The product of the host in the conjugate chart is natural for both outer codes.** -/
theorem hostMulT_hom : Carrier.Hom ((M.DL.tensor M.AR).tensor (M.DL.tensor M.AR)) (M.DL.tensor M.AR) M.hostMulT := by
  exact Carrier.hom_openedMul (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic)
    (Carrier.hom_copy_of_carrierMagic M.AR M.AR_magic) M.fourCycle_hom.adjoint

/-- **Composition in the conjugate chart is `a^(1/2)` times the twisted product of the host**:
`G'_L m'_Z = a^(-1/2) comp (G'_L ⊗ G'_L)`. -/
theorem chartT_mul_hostMulT :
    outerChartL ((core D.presentation).map star) (fineIncidence charts.right) * M.hostMulT =
      (chartUnitScale (Fin q) pair.rightSupport)⁻¹ • (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
          (1 : Matrix (Fin q) (Fin q) ℂ))) *
          (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
            (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ)) *
        (outerChartL ((core D.presentation).map star) (fineIncidence charts.right) ⊗ₖ
          outerChartL ((core D.presentation).map star) (fineIncidence charts.right))) := by
  have : Nonempty (Fin q) := ⟨(Classical.arbitrary pair.rightSupport).val⟩
  have hq : ((Real.sqrt (Fintype.card (Fin q)) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card (Fin q) := by exact_mod_cast Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr this).ne'
  have hm : matrixLetterScale (Fin q) ≠ 0 := inv_ne_zero hq
  have h := congrArg (fun X => X.map star) (outerChartL_mul_hostMul charts.right charts.rightForm M.hadamard)
  set E := ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
          (1 : Matrix (Fin q) (Fin q) ℂ))) *
          (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
            (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ)) with hEdef
  have hE : E.map star = E := by
    have e : E = (matrixLetterScale (Fin q))⁻¹ • matrixLetterMul (Fin q) := by
      rw [hEdef, matrixLetterMul_eq, smul_smul, inv_mul_cancel₀ hm, one_smul]
    rw [e]
    ext p r
    simp only [Matrix.map_apply, Matrix.smul_apply, matrixLetterMul, Matrix.of_apply, smul_eq_mul,
      matrixLetterScale, Complex.star_def]
    simp [map_inv₀, Complex.conj_ofReal, apply_ite (starRingEnd ℂ)]
  have hs : star (chartUnitScale (Fin q) pair.rightSupport) = chartUnitScale (Fin q) pair.rightSupport := by
    rw [chartUnitScale_eq charts.right, Complex.star_def, Complex.conj_ofReal]
  have smulS : ∀ {m n : Type} (c : ℂ) (A : Matrix m n ℂ), (c • A).map star = star c • A.map star := by
    intro m n c A; ext i j; simp
  have kronS : ∀ {m n m' n' : Type} (A : Matrix m n ℂ) (B : Matrix m' n' ℂ),
      (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := by
    intro m n m' n' A B; ext i j; simp [kroneckerMap_apply]
  simp only [starMap_mul, smulS, kronS, hE, star_inv₀, hs] at h
  rw [chartT_eq_map_star, M.hostMulT_eq_map_star]
  exact h

include M in
/-- **The conjugate chart sends the unit of the host to a multiple of the identity.** -/
theorem chartT_mul_onesCol :
    outerChartL ((core D.presentation).map star) (fineIncidence charts.right) * onesCol (pair.rightSupport × Fin q) =
      chartUnitScale (Fin q) pair.rightSupport • (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ) := by
  have hs : star (chartUnitScale (Fin q) pair.rightSupport) = chartUnitScale (Fin q) pair.rightSupport := by
    rw [chartUnitScale_eq charts.right, Complex.star_def, Complex.conj_ofReal]
  have ho : (onesCol (pair.rightSupport × Fin q)).map star = onesCol (pair.rightSupport × Fin q) := by
    ext i j; simp [onesCol]
  rw [chartT_eq_map_star, ← ho, ← starMap_mul, outerChartL_mul_onesCol charts.right M.hadamard]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', hs]
  congr 1
  simp [Matrix.mul_apply, coordinateCopy, Carrier.onesRow]

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
