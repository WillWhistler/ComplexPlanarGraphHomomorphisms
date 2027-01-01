module

public import SymPlGH.Evaluation.Odd.Structure.ShoreMatrices
public import SymPlGH.Evaluation.Odd.Structure.MixedFourCycle

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrices of a chart of one shore read in the host of the other (Section 15)

Lemma 15.16 (the chart `G_L(e_λ ⊗ e_y) = a^(1/2) P_λ Q_y`, `Q_y P_λ` being a combination of the `P_κ Q_z` with
`z` in the class of `y`; the source `H`; the four-cycle `S` and the double fine compression).

* `unitSlice_apply`, `unitSliceL_apply`: the unit slices `(1 ⊗ u) ρ^*`, `(u ⊗ 1) λ^*` of the coordinate unit;
* `chartL_transport`: **for charts `G_σ = G(H_σ, J_σ)`, `G_τ = G(H_τ, J_τ)` with `H_τ H_τ^* = q`, the chart of `τ` on
  the unit slice `D_τ ⊗ u`, carried by `q^(-1/2) H_σ` and its conjugate, is `G_σ` on `u ⊗ c_D⁻¹ J_τ`**:
  `G_σ^* (f ⊗ f̄) G_τ (1 ⊗ u) = (u ⊗ 1) c_D⁻¹ J_τ`, `c_D` the row sum of `J_σ`;
* `fineIncidence_rowSum`: the row sums of a class incidence;
* `fourCycleS_slide`, `transitS_slide`: **the four-cycle of the S-host keeps the range of `1 ⊗ J_R`, and the mirror
  four-cycle that of `1 ⊗ J_L`**, through the double fine compression of Lemma 15.16 and its second exchange.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Kronecker

/-- The entry of `(1 ⊗ onesCol)` times the adjoint right unitor matrix at `((t, x), m)` is one if
    `t = m` and zero otherwise. -/
theorem unitSlice_apply {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (t : T) (x : I) (m : T) :
    (((1 : Matrix T T ℂ) ⊗ₖ onesCol I) * (Carrier.rightUnitorMat T)ᴴ) (t, x) m = if t = m then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Carrier.rightUnitorMat, onesCol, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The entry of `(onesCol ⊗ 1)` times the adjoint left unitor matrix at `((l, y), y')` is one if
    `y = y'` and zero otherwise. -/
theorem unitSliceL_apply {S I : Type} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] (l : S) (y y' : I) :
    ((onesCol S ⊗ₖ (1 : Matrix I I ℂ)) * (Carrier.leftUnitorMat I)ᴴ) (l, y) y' = if y = y' then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Carrier.leftUnitorMat, onesCol, kroneckerMap_apply, Matrix.one_apply]

/-- The left chart of one shore read in the host of the other. -/
theorem chartL_transport {I S T : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype T]
    [DecidableEq T] (Hσ Hτ : Matrix I I ℂ) (Jσ : Matrix I S ℂ) (Jτ : Matrix I T ℂ) (cD : ℂ) (hcD : cD ≠ 0)
    (hτ : Hτ * Hτᴴ = (Fintype.card I : ℂ) • (1 : Matrix I I ℂ)) (hrow : ∀ i, ∑ l, Jσ i l = cD)
    (hiso : (outerChartL Hσ Jσ)ᴴ * outerChartL Hσ Jσ = 1) (hq : (Fintype.card I : ℂ) ≠ 0) :
    (outerChartL Hσ Jσ)ᴴ * (((hadamardClassScale I • Hσ) ⊗ₖ (hadamardClassScale I • Hσ).map star) *
        outerChartL Hτ Jτ) * (((1 : Matrix T T ℂ) ⊗ₖ onesCol I) * (Carrier.rightUnitorMat T)ᴴ) =
      ((onesCol S ⊗ₖ (1 : Matrix I I ℂ)) * (Carrier.leftUnitorMat I)ᴴ) * (cD⁻¹ • Jτ) := by
  have hc := hadamardClassScale_mul_self (D := I)
  have hcs : star (hadamardClassScale I) = hadamardClassScale I := hadamardClassScale_adjoint
  have hτe : ∀ a b, ∑ x, Hτ a x * star (Hτ b x) = if a = b then (Fintype.card I : ℂ) else 0 := by
    intro a b
    have := congrFun (congrFun hτ a) b
    rw [Matrix.mul_apply] at this
    simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  have key : (((hadamardClassScale I • Hσ) ⊗ₖ (hadamardClassScale I • Hσ).map star) * outerChartL Hτ Jτ) *
      (((1 : Matrix T T ℂ) ⊗ₖ onesCol I) * (Carrier.rightUnitorMat T)ᴴ) =
      outerChartL Hσ Jσ * (((onesCol S ⊗ₖ (1 : Matrix I I ℂ)) * (Carrier.leftUnitorMat I)ᴴ) * (cD⁻¹ • Jτ)) := by
    have e1 : ∀ a b m, (outerChartL Hτ Jτ * (((1 : Matrix T T ℂ) ⊗ₖ onesCol I) * (Carrier.rightUnitorMat T)ᴴ))
        (a, b) m = hadamardClassScale I * Jτ a m * (if a = b then (Fintype.card I : ℂ) else 0) := by
      intro a b m
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [unitSlice_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_ite_irrel, Finset.sum_const_zero]
      have hs : ∑ x, outerChartL Hτ Jτ (a, b) (m, x) =
          hadamardClassScale I * Jτ a m * ∑ x, Hτ a x * star (Hτ b x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [outerChartL, of_apply]
        ring
      simp only [ite_true]
      rw [hs, hτe]
      split_ifs <;> simp
    have e2 : ∀ l y m, (((onesCol S ⊗ₖ (1 : Matrix I I ℂ)) * (Carrier.leftUnitorMat I)ᴴ) * (cD⁻¹ • Jτ)) (l, y) m =
        cD⁻¹ * Jτ y m := by
      intro l y m
      rw [Matrix.mul_apply]
      simp only [unitSliceL_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ext ⟨i, j⟩ m
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [e1, e2]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [outerChartL, of_apply, kroneckerMap_apply, Matrix.smul_apply, map_apply, smul_eq_mul, star_mul',
      hcs]
    have hl : ∑ l, hadamardClassScale I * (Jσ i l * Hσ i a * star (Hσ j a)) * (cD⁻¹ * Jτ a m) =
        hadamardClassScale I * (∑ l, Jσ i l) * Hσ i a * star (Hσ j a) * (cD⁻¹ * Jτ a m) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hl, hrow i]
    have hcc : hadamardClassScale I * hadamardClassScale I * (Fintype.card I : ℂ) = 1 := by
      rw [hc, inv_mul_cancel₀ hq]
    field_simp
    linear_combination (hadamardClassScale I * Hσ i a * star (Hσ j a) * Jτ a m) * hcc
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, hiso, Matrix.one_mul]

section Slides

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (D : MaskedHadamardClassNumbering Hᵀ T)
  (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard) [Nonempty S] [Nonempty T]

/-- The rows of the fine incidence matrix sum to the class scale. -/
theorem fineIncidence_rowSum (i : Fin q) :
    ∑ l, fineIncidence C i l = hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) := by
  simp [fineIncidence, hadamardClassIncidence, Matrix.submatrix_apply]

/-- The second probe exchange of the transposed source crossing of `Hᵀ` is the transposed source
    crossing of `H`. -/
theorem crossing_swap :
    secondProbeExchange (checkerboardSourceCrossing Hᵀ)ᵀ = (checkerboardSourceCrossing H)ᵀ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [secondProbeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Matrix.transpose_apply, checkerboardSourceCrossing, checkerboardEncoderPhase_apply,
    Matrix.of_apply, star_mul, star_star]
  ring

include F G in
/-- The fine incidence slides through the four-cycle into the double fine four-cycle. -/
theorem fourCycleS_slide :
    fourCycleS C F hadamard * ((1 : Matrix S S ℂ) ⊗ₖ fineIncidence D) =
      (fineIncidence D ⊗ₖ (1 : Matrix S S ℂ)) * doubleFineFourCycle C D := by
  have iC : (fineIncidence C)ᴴ * fineIncidence C = 1 := fineIncidence_isometry C
  have iD : (fineIncidence D)ᴴ * fineIncidence D = 1 := fineIncidence_isometry D
  have fromL := F.fineFourCycle_slide hadamard
  have fromR : (checkerboardSourceCrossing H)ᵀ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ fineIncidence D) =
      (fineIncidence D ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * secondProbeExchange G.fineFourCycle := by
    have slide := secondProbeExchange_carrierSlide (fineIncidence D) (checkerboardSourceCrossing Hᵀ)ᵀ
      G.fineFourCycle (G.fineFourCycle_slide hadamard.transpose)
    rw [crossing_swap] at slide
    exact slide
  obtain ⟨-, -, lSlide, -⟩ := two_probe_chart_compression (fineIncidence C) (fineIncidence D) iC iD
    (checkerboardSourceCrossing H)ᵀ F.fineFourCycle (secondProbeExchange G.fineFourCycle) fromL fromR
  rw [← fineFourCycle_eq_fourCycleS C F hadamard]
  exact lSlide

include F G in
/-- The fine incidence slides through the transit into the conjugate second probe exchange. -/
theorem transitS_slide :
    transitS D G hadamard.transpose * ((1 : Matrix T T ℂ) ⊗ₖ fineIncidence C) =
      (fineIncidence C ⊗ₖ (1 : Matrix T T ℂ)) * (secondProbeExchange (doubleFineFourCycle C D)).map star := by
  have iC : (fineIncidence C)ᴴ * fineIncidence C = 1 := fineIncidence_isometry C
  have iD : (fineIncidence D)ᴴ * fineIncidence D = 1 := fineIncidence_isometry D
  have fromL := F.fineFourCycle_slide hadamard
  have fromR : (checkerboardSourceCrossing H)ᵀ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ fineIncidence D) =
      (fineIncidence D ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * secondProbeExchange G.fineFourCycle := by
    have slide := secondProbeExchange_carrierSlide (fineIncidence D) (checkerboardSourceCrossing Hᵀ)ᵀ
      G.fineFourCycle (G.fineFourCycle_slide hadamard.transpose)
    rw [crossing_swap] at slide
    exact slide
  obtain ⟨-, -, -, rSlide⟩ := two_probe_chart_compression (fineIncidence C) (fineIncidence D) iC iD
    (checkerboardSourceCrossing H)ᵀ F.fineFourCycle (secondProbeExchange G.fineFourCycle) fromL fromR
  have rightSlide := secondProbeExchange_carrierSlide (fineIncidence C) (secondProbeExchange G.fineFourCycle)
    _ rSlide
  have hss : secondProbeExchange (secondProbeExchange G.fineFourCycle) = G.fineFourCycle := by
    ext ⟨a, b⟩ ⟨c, d⟩; rfl
  rw [hss, fineFourCycle_eq_fourCycleS D G hadamard.transpose] at rightSlide
  have hT : transitS D G hadamard.transpose = (fourCycleS D G hadamard.transpose).map star := by
    ext i j; simp only [fourCycleS, map_apply, star_star]
  have h1 : ((1 : Matrix T T ℂ)).map star = 1 := by
    ext i j; simp only [map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hJ := fineIncidence_real C
  have := congrArg (fun M => M.map star) rightSlide
  simp only [starMap_mul, kronecker_map_star, hJ, h1] at this
  rw [hT]
  exact this

end Slides

end SymPlGH.Evaluation.Odd
