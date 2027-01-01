module

public import SymPlGH.Paper.Section14StepsChannelPhase

/-!
# The matrices of a vector (Section 14.6, Lemma 14.17, the part `The matrices of a vector')

Let a wire `Y` be passed by the colour of a side with the blocks `P_{zx}`: orthogonal projections on `Y`
with sum `I` in every row and every column. For a vector `ψ` on `Y` the *matrices of `ψ`* are the
matrices `G_μ` on the colours with the entries `G_μ(z, x) = ⟨e_μ, P_{zx} ψ⟩` (`vecMatrices`).

* `blocks_orth`: projections with sum `I` are pairwise orthogonal;
* `sum_vecMatrices_adj_mul`, `sum_vecMatrices_mul_adj`: `∑_μ G_μ^* G_μ = ‖ψ‖² I = ∑_μ G_μ G_μ^*`;
* `vecMatrices_mulVec_one`, `vecMatrices_adj_mulVec_one`: `G_μ 𝟙 = ψ_μ 𝟙` and `G_μ^* 𝟙 = conj ψ_μ 𝟙`;
* `criterionMatrix_apply`, `criterionMatrix_nonneg`, `vecMatrices_eq_zero_of_criterion`: the matrix
  `A = ‖ψ‖⁻² ∑_μ conj ψ_μ G_μ` of the criterion on parts has the entries `‖ψ‖⁻² ⟨ψ, P_{zx} ψ⟩ ≥ 0`, and it
  vanishes only where every `G_μ` does;
* `vecChannel_unital`, `vecChannel_tp`, `vecChannel_ones`: the normalised family `G_μ / ‖ψ‖` is unital,
  preserves the trace and fixes `𝟙𝟙^*` (the channel `Φ_ψ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsChannelBridge

open Matrix SymPlGH.Paper.StepsChannel
open scoped ComplexOrder

variable {ι Y κ : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype κ] [DecidableEq κ]

/-- **Projections with sum `I` are pairwise orthogonal.** -/
theorem blocks_orth (P : κ → Matrix Y Y ℂ) (herm : ∀ i, (P i)ᴴ = P i) (idem : ∀ i, P i * P i = P i)
    (sum : ∑ i, P i = 1) {i j : κ} (hij : i ≠ j) : P i * P j = 0 := by
  have term : ∀ i, (P i * P j)ᴴ * (P i * P j) = P j * P i * P j := by
    intro i
    rw [conjTranspose_mul, herm, herm]
    calc P j * P i * (P i * P j) = P j * (P i * P i) * P j := by simp only [Matrix.mul_assoc]
      _ = P j * P i * P j := by rw [idem]
  have whole : ∑ i, P j * P i * P j = P j := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum, Matrix.mul_one, idem]
  have rest : ∑ i ∈ Finset.univ.erase j, P j * P i * P j = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun i => P j * P i * P j) (Finset.mem_univ j)
    rw [whole, idem, idem] at this
    exact (add_eq_left.mp this)
  have tr0 : ∑ i ∈ Finset.univ.erase j, trace ((P i * P j)ᴴ * (P i * P j)) = 0 := by
    simp only [term]
    rw [← trace_sum, rest, trace_zero]
  have nonneg : ∀ i ∈ Finset.univ.erase j, 0 ≤ trace ((P i * P j)ᴴ * (P i * P j)) :=
    fun i _ => (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp tr0 i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp this


/-- **The blocks of a passage** of the colours `ι` through a wire `Y`: orthogonal projections with sum
`I` in every row and every column. -/
structure PassageBlocks (P : ι → ι → Matrix Y Y ℂ) : Prop where
  herm : ∀ z x, (P z x)ᴴ = P z x
  idem : ∀ z x, P z x * P z x = P z x
  row : ∀ z, ∑ x, P z x = 1
  col : ∀ x, ∑ z, P z x = 1

/-- **The matrices of a vector** `ψ` on `Y`: `G_μ(z, x) = ⟨e_μ, P_{zx} ψ⟩`. -/
def vecMatrices (P : ι → ι → Matrix Y Y ℂ) (ψ : Y → ℂ) (μ : Y) : Matrix ι ι ℂ :=
  Matrix.of fun z x => (P z x *ᵥ ψ) μ

/-- `‖ψ‖²`, as a complex number. -/
def nsq (ψ : Y → ℂ) : ℂ := star ψ ⬝ᵥ ψ

theorem inner_mulVec (A B : Matrix Y Y ℂ) (ψ : Y → ℂ) :
    ∑ μ, star ((A *ᵥ ψ) μ) * (B *ᵥ ψ) μ = star ψ ⬝ᵥ ((Aᴴ * B) *ᵥ ψ) := by
  have : ∑ μ, star ((A *ᵥ ψ) μ) * (B *ᵥ ψ) μ = star (A *ᵥ ψ) ⬝ᵥ (B *ᵥ ψ) := rfl
  rw [this, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- `‖ψ‖²` is the real number `∑_μ |ψ_μ|²`. -/
def nsqR (ψ : Y → ℂ) : ℝ := ∑ μ, Complex.normSq (ψ μ)

theorem nsq_eq (ψ : Y → ℂ) : nsq ψ = (nsqR ψ : ℂ) := by
  rw [nsq, nsqR, Complex.ofReal_sum, dotProduct]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mul_comm, ← Complex.mul_conj]; rfl

theorem nsqR_nonneg (ψ : Y → ℂ) : 0 ≤ nsqR ψ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem nsqR_pos {ψ : Y → ℂ} (h : ψ ≠ 0) : 0 < nsqR ψ := by
  refine lt_of_le_of_ne (nsqR_nonneg ψ) fun e => h ?_
  funext μ
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun ν _ => Complex.normSq_nonneg (ψ ν))).mp e.symm μ
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp this

variable {P : ι → ι → Matrix Y Y ℂ}

theorem PassageBlocks.mul_row (h : PassageBlocks P) (z : ι) {x x' : ι} (hx : x ≠ x') :
    P z x * P z x' = 0 :=
  blocks_orth (P z) (h.herm z) (h.idem z) (h.row z) hx

theorem PassageBlocks.mul_col (h : PassageBlocks P) (x : ι) {z z' : ι} (hz : z ≠ z') :
    P z x * P z' x = 0 :=
  blocks_orth (fun z => P z x) (fun z => h.herm z x) (fun z => h.idem z x) (h.col x) hz

theorem PassageBlocks.inner_self (h : PassageBlocks P) (z x : ι) (ψ : Y → ℂ) :
    star ψ ⬝ᵥ (P z x *ᵥ ψ) = nsq (P z x *ᵥ ψ) := by
  have := inner_mulVec (P z x) (P z x) ψ
  rw [h.herm, h.idem] at this
  exact this.symm

theorem sum_vecMatrices_adj_mul (h : PassageBlocks P) (ψ : Y → ℂ) :
    ∑ μ, (vecMatrices P ψ μ)ᴴ * vecMatrices P ψ μ = nsq ψ • (1 : Matrix ι ι ℂ) := by
  ext x x'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, vecMatrices, of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [inner_mulVec, h.herm]
  by_cases hx : x = x'
  · subst hx
    simp only [h.idem, ite_true, mul_one]
    rw [← dotProduct_sum, ← sum_mulVec, h.col, one_mulVec]; rfl
  · simp only [h.mul_row _ hx, zero_mulVec, dotProduct_zero, Finset.sum_const_zero, hx, ite_false, mul_zero]

theorem sum_vecMatrices_mul_adj (h : PassageBlocks P) (ψ : Y → ℂ) :
    ∑ μ, vecMatrices P ψ μ * (vecMatrices P ψ μ)ᴴ = nsq ψ • (1 : Matrix ι ι ℂ) := by
  ext z z'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, vecMatrices, of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have : ∀ x, ∑ μ, (P z x *ᵥ ψ) μ * star ((P z' x *ᵥ ψ) μ) = star ψ ⬝ᵥ ((P z' x * P z x) *ᵥ ψ) := by
    intro x
    rw [← h.herm z' x, ← inner_mulVec, h.herm]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  simp only [this]
  by_cases hz : z = z'
  · subst hz
    simp only [h.idem, ite_true, mul_one]
    rw [← dotProduct_sum, ← sum_mulVec, h.row, one_mulVec]; rfl
  · simp only [h.mul_col _ (Ne.symm hz), zero_mulVec, dotProduct_zero, Finset.sum_const_zero, hz, ite_false,
      mul_zero]

theorem vecMatrices_mulVec_one (h : PassageBlocks P) (ψ : Y → ℂ) (μ : Y) :
    vecMatrices P ψ μ *ᵥ (fun _ => (1 : ℂ)) = fun _ => ψ μ := by
  funext z
  show ∑ x, vecMatrices P ψ μ z x * 1 = ψ μ
  simp only [vecMatrices, of_apply, mul_one]
  rw [← Finset.sum_apply μ Finset.univ (fun x => P z x *ᵥ ψ), ← sum_mulVec, h.row, one_mulVec]

theorem vecMatrices_adj_mulVec_one (h : PassageBlocks P) (ψ : Y → ℂ) (μ : Y) :
    (vecMatrices P ψ μ)ᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => star (ψ μ) := by
  funext x
  show ∑ z, (vecMatrices P ψ μ)ᴴ x z * 1 = star (ψ μ)
  simp only [conjTranspose_apply, vecMatrices, of_apply, mul_one]
  rw [← star_sum, ← Finset.sum_apply μ Finset.univ (fun z => P z x *ᵥ ψ), ← sum_mulVec, h.col, one_mulVec]

/-- **The matrix of the criterion on parts**, `A = ‖ψ‖⁻² ∑_μ conj ψ_μ G_μ`. -/
def criterionMatrix (P : ι → ι → Matrix Y Y ℂ) (ψ : Y → ℂ) : Matrix ι ι ℂ :=
  (nsq ψ)⁻¹ • ∑ μ, star (ψ μ) • vecMatrices P ψ μ

theorem criterionMatrix_apply (h : PassageBlocks P) (ψ : Y → ℂ) (z x : ι) :
    criterionMatrix P ψ z x = (nsq ψ)⁻¹ * nsq (P z x *ᵥ ψ) := by
  rw [← h.inner_self]
  simp only [criterionMatrix, Matrix.smul_apply, Matrix.sum_apply, vecMatrices, of_apply, smul_eq_mul]
  rfl

theorem criterionMatrix_nonneg (h : PassageBlocks P) (ψ : Y → ℂ) (z x : ι) :
    0 ≤ criterionMatrix P ψ z x := by
  rw [criterionMatrix_apply h, nsq_eq, nsq_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact Complex.zero_le_real.mpr (mul_nonneg (inv_nonneg.mpr (nsqR_nonneg _)) (nsqR_nonneg _))

theorem vecMatrices_eq_zero_of_criterion (h : PassageBlocks P) {ψ : Y → ℂ} (hψ : ψ ≠ 0) {z x : ι}
    (hA : criterionMatrix P ψ z x = 0) (μ : Y) : vecMatrices P ψ μ z x = 0 := by
  rw [criterionMatrix_apply h, nsq_eq, nsq_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_eq_zero, mul_eq_zero] at hA
  rcases hA with hA | hA
  · exact absurd (inv_eq_zero.mp hA) (nsqR_pos hψ).ne'
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ => Complex.normSq_nonneg ((P z x *ᵥ ψ) μ))).mp hA μ
      (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp this

/-- **The normalised matrices** `G_μ / ‖ψ‖`, a Kraus family of the channel `Φ_ψ`. -/
def vecChannel (P : ι → ι → Matrix Y Y ℂ) (ψ : Y → ℂ) (μ : Y) : Matrix ι ι ℂ :=
  (((Real.sqrt (nsqR ψ))⁻¹ : ℝ) : ℂ) • vecMatrices P ψ μ

theorem vecChannel_scale {ψ : Y → ℂ} (hψ : ψ ≠ 0) :
    star ((((Real.sqrt (nsqR ψ))⁻¹ : ℝ) : ℂ)) * (((Real.sqrt (nsqR ψ))⁻¹ : ℝ) : ℂ) * nsq ψ = 1 := by
  rw [Complex.star_def, Complex.conj_ofReal, nsq_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  have h1 := Real.mul_self_sqrt (nsqR_nonneg ψ)
  have h2 : Real.sqrt (nsqR ψ) ≠ 0 := (Real.sqrt_pos.mpr (nsqR_pos hψ)).ne'
  field_simp
  linarith

theorem vecChannel_tp (h : PassageBlocks P) {ψ : Y → ℂ} (hψ : ψ ≠ 0) :
    ∑ μ, (vecChannel P ψ μ)ᴴ * vecChannel P ψ μ = 1 := by
  simp only [vecChannel, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum,
    sum_vecMatrices_adj_mul h]
  rw [mul_comm (((Real.sqrt (nsqR ψ))⁻¹ : ℝ) : ℂ), vecChannel_scale hψ, one_smul]

theorem vecChannel_unital (h : PassageBlocks P) {ψ : Y → ℂ} (hψ : ψ ≠ 0) :
    ∑ μ, vecChannel P ψ μ * (vecChannel P ψ μ)ᴴ = 1 := by
  simp only [vecChannel, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum,
    sum_vecMatrices_mul_adj h]
  rw [vecChannel_scale hψ, one_smul]

theorem vecChannel_ones (h : PassageBlocks P) {ψ : Y → ℂ} (hψ : ψ ≠ 0) :
    kraus (vecChannel P ψ) ones = ones := by
  have e : ∀ μ, vecChannel P ψ μ * ones * (vecChannel P ψ μ)ᴴ =
      ((((Real.sqrt (nsqR ψ))⁻¹ : ℝ) : ℂ) * star ((((Real.sqrt (nsqR ψ))⁻¹ : ℝ) : ℂ)) *
        (ψ μ * star (ψ μ))) • ones := by
    intro μ
    ext z z'
    have h1 := congrFun (vecMatrices_mulVec_one h ψ μ) z
    have h2 := congrFun (vecMatrices_mulVec_one h ψ μ) z'
    simp only [mulVec, dotProduct, mul_one] at h1 h2
    simp only [vecChannel, ones, Matrix.mul_apply, of_apply, mul_one, Matrix.smul_apply, conjTranspose_apply,
      smul_eq_mul, star_mul', ← Finset.mul_sum]
    rw [← star_sum, h1, h2]
    ring
  rw [kraus]
  simp only [e, ← Finset.sum_smul, ← Finset.mul_sum]
  have : ∑ μ, ψ μ * star (ψ μ) = nsq ψ := by
    rw [nsq, dotProduct]; exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  rw [this, mul_comm _ (star _), vecChannel_scale hψ, one_smul]

end SymPlGH.Paper.StepsChannelBridge
