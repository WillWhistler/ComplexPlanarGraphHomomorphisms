module

public import SymPlGH.Paper.Section14StepsWeightWire
public import SymPlGH.Paper.Section14StepsKrausCoeffs

/-!
# The coefficients of the matrices of a weight and the projection `P_Y` (Section 14.6, Lemma 14.18)

By the normal form of the channel of a weight, `V_y = W ∑_k v_{yk} E'_k` with `∑_y v_{yk} conj(v_{yk'}) = n_f [k = k']`
and `v_{y0} = f_y` (`exists_weight_coeffs`). With the matrix `Vc = (v_{yk})` of the coefficients, the projection
onto the space `𝕐_f` of the weight is `P_Y = n_f⁻¹ Vc Vc^*` (`PY`).

* `PY_herm`, `PY_idem`, `PY_mulVec_f`, `trace_PY`: `P_Y` is an orthogonal projection of rank `r_f`, the number
  of minimal projections `E'_k`, and `f ∈ 𝕐_f`;
* `trace_Vm_Vm` : when the `E'_k` have one rank `m`, `tr(V_{y'}^* V_y) = m n_f P_Y(y, y')`, so that `P_Y` is
  `(m n_f)⁻¹` times the Gram matrix of the family `(V_y)`; and `m r_f = n` (`rank_mul_card`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWeight

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] (S : SideAlgebra ι r d)

local notation "nn" => (Fintype.card ι : ℂ)

variable {A B : Matrix ι ι ℂ} {f : ι → ℂ}

/-- **The coefficients of the matrices of a weight.** -/
theorem exists_weight_coeffs [Nonempty ι] (hA : A.IsHadamard) (hB : B.IsHadamard) (hf : f ≠ 0)
    (Bs : Set (Matrix ι ι ℂ)) {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) (h1 : W *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1)
    (hform : ∀ X, kraus (weightFamily A B f) X = ∑ k : Cls S Bs, W * Ep S Bs k * X * Ep S Bs k * Wᴴ) :
    ∃ v : ι → Cls S Bs → ℂ, (∀ y, Vm A B f y = ∑ k, v y k • (W * Ep S Bs k)) ∧
      (∀ k k', ∑ y, v y k * conj (v y k') = if k = k' then nf f else 0) ∧
      ∀ y, v y (Quotient.mk _ 0) = f y := by
  obtain ⟨c, hc, horth⟩ := exists_coeffs S Bs (weightFamily A B f) hU hform
  refine ⟨fun y k => snf f * c y k, fun y => ?_, fun k k' => ?_, fun y => ?_⟩
  · have e : Vm A B f y = snf f • weightFamily A B f y := by
      rw [weightFamily, smul_smul, mul_inv_cancel₀ (snf_ne_zero f hf), one_smul]
    rw [e, hc y, Finset.smul_sum]
    simp only [smul_smul]
  · have : ∀ y, snf f * c y k * conj (snf f * c y k') = nf f * (c y k * conj (c y k')) := fun y => by
      rw [map_mul, conj_snf, ← snf_mul_snf]; ring
    simp only [this, ← Finset.mul_sum, horth]
    split_ifs <;> simp
  · -- `V_y 𝟙 = f_y 𝟙` read in the normal form
    have hv := Vm_mulVec_one f hA hB y
    have e : Vm A B f y = snf f • weightFamily A B f y := by
      rw [weightFamily, smul_smul, mul_inv_cancel₀ (snf_ne_zero f hf), one_smul]
    have one : ∀ k : Cls S Bs, (W * Ep S Bs k) *ᵥ (fun _ => (1 : ℂ)) =
        if (Quotient.mk _ 0 : Cls S Bs) = k then (fun _ => (1 : ℂ)) else (0 : ι → ℂ) := fun k => by
      rw [← mulVec_mulVec, Ep_mulVec_one]
      split_ifs
      · exact h1
      · exact mulVec_zero _
    rw [e, hc y, smul_mulVec, Matrix.sum_mulVec] at hv
    simp only [smul_mulVec, one, smul_ite, smul_zero] at hv
    rw [Finset.sum_ite_eq] at hv
    simp only [Finset.mem_univ, ite_true, smul_smul] at hv
    obtain ⟨z⟩ := ‹Nonempty ι›
    have := congrFun hv z
    simpa using this

variable {K : Type} [Fintype K] [DecidableEq K] (v : ι → K → ℂ)

/-- **The projection onto the space of the weight**, `P_Y = n_f⁻¹ Vc Vc^*`. -/
def PY (f : ι → ℂ) : Matrix ι ι ℂ := (nf f)⁻¹ • (Matrix.of v * (Matrix.of v)ᴴ)

variable {v}

theorem gram_of (horth : ∀ k k', ∑ y, v y k * conj (v y k') = if k = k' then nf f else 0) :
    (Matrix.of v)ᴴ * Matrix.of v = nf f • 1 := by
  ext k k'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have := horth k' k
  rw [show (∑ y, star (v y k) * v y k') = ∑ y, v y k' * conj (v y k) from
    Finset.sum_congr rfl fun y _ => mul_comm _ _, this]
  by_cases h : k = k' <;> simp [h, eq_comm]

theorem PY_herm : (PY v f)ᴴ = PY v f := by
  simp only [PY, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀]
  congr 1
  simp only [nf, star_sum, star_mul', Complex.star_def, Complex.conj_conj]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => mul_comm _ _)

theorem PY_idem (hf : f ≠ 0) (horth : ∀ k k', ∑ y, v y k * conj (v y k') = if k = k' then nf f else 0) :
    PY v f * PY v f = PY v f := by
  simp only [PY, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show Matrix.of v * (Matrix.of v)ᴴ * (Matrix.of v * (Matrix.of v)ᴴ) =
    Matrix.of v * ((Matrix.of v)ᴴ * Matrix.of v) * (Matrix.of v)ᴴ by simp only [Matrix.mul_assoc],
    gram_of horth, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  congr 1
  field_simp [nf_ne_zero hf]

theorem PY_mulVec_f (hf : f ≠ 0) (horth : ∀ k k', ∑ y, v y k * conj (v y k') = if k = k' then nf f else 0)
    (k₀ : K) (h0 : ∀ y, v y k₀ = f y) : PY v f *ᵥ f = f := by
  have hfv : f = Matrix.of v *ᵥ Pi.single k₀ 1 := by
    funext y; simp [mulVec, dotProduct, Pi.single_apply, h0]
  calc PY v f *ᵥ f = PY v f *ᵥ (Matrix.of v *ᵥ Pi.single k₀ 1) := by rw [← hfv]
    _ = f := by
      rw [PY, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc, gram_of horth, Matrix.mul_smul, Matrix.mul_one,
        smul_mulVec, smul_smul, inv_mul_cancel₀ (nf_ne_zero hf), one_smul, ← hfv]

theorem trace_PY (hf : f ≠ 0) (horth : ∀ k k', ∑ y, v y k * conj (v y k') = if k = k' then nf f else 0) :
    trace (PY v f) = Fintype.card K := by
  rw [PY, trace_smul, trace_mul_comm, gram_of horth, trace_smul, trace_one, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (nf_ne_zero hf), one_mul]

theorem PY_apply (y y' : ι) : PY v f y y' = (nf f)⁻¹ * ∑ k, v y k * conj (v y' k) := by
  simp only [PY, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, smul_eq_mul]
  rfl

/-- `∑_k tr E'_k = n`: with one rank `m`, `m r_f = n`. -/
theorem rank_mul_card (Bs : Set (Matrix ι ι ℂ)) {m : ℂ} (hrank : ∀ k, trace (Ep S Bs k) = m) :
    (Fintype.card (Cls S Bs) : ℂ) * m = nn := by
  have := congrArg trace (sum_Ep S Bs)
  rw [trace_sum, trace_one] at this
  simp only [hrank, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  exact this

/-- **The Gram matrix of the matrices of the weight**: `tr(V_{y'}^* V_y) = m n_f P_Y(y, y')`. -/
theorem trace_Vm_Vm (Bs : Set (Matrix ι ι ℂ)) {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1) {m : ℂ}
    (hrank : ∀ k, trace (Ep S Bs k) = m) {w : ι → Cls S Bs → ℂ}
    (hrep : ∀ y, Vm A B f y = ∑ k, w y k • (W * Ep S Bs k)) (hf : f ≠ 0) (y y' : ι) :
    trace ((Vm A B f y')ᴴ * Vm A B f y) = m * nf f * PY w f y y' := by
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  have basic : ∀ k k' : Cls S Bs, trace ((W * Ep S Bs k)ᴴ * (W * Ep S Bs k')) = if k = k' then m else 0 :=
    fun k k' => by
    rw [conjTranspose_mul, Ep_herm, show Ep S Bs k * Wᴴ * (W * Ep S Bs k') = Ep S Bs k * (Wᴴ * W) * Ep S Bs k'
      by simp only [Matrix.mul_assoc], WW, Matrix.mul_one, Ep_mul]
    split_ifs
    · exact hrank k
    · exact trace_zero _ _
  rw [hrep, hrep, conjTranspose_sum]
  simp only [conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, trace_sum,
    trace_smul, basic, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [PY_apply, ← mul_assoc, mul_assoc m, mul_inv_cancel₀ (nf_ne_zero hf), mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rw [show star (w y' k) = conj (w y' k) from rfl]; ring

end SymPlGH.Paper.StepsWeight
