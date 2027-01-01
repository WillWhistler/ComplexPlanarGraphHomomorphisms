module

public import SymPlGH.Hardness.Sorted.PumpChannel

/-!
# The limit of the averaging map (Lemma 28.3)

For a Hadamard factor `H` the powers `Φ^j` of the averaging map converge to a linear map `Π`,
the orthogonal projection, for the inner product `⟨X, X'⟩ = tr(X X'ᴴ)`, onto the space of the
matrices that have every quotient `q_{cc'}` of two columns of `H` as an eigenvector; and parts
(ii) and (iii) of Lemma 28.2 hold for `Π` in place of `Φ`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset
open scoped ComplexConjugate ComplexOrder BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- The matrices that have every quotient `q_{cc'}` of two columns of `K` as an eigenvector. -/
def QuotientEigen (K : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  {X | ∀ c c' : ι, ∃ μ : ℂ, X *ᵥ w K c c' = μ • w K c c'}

section Generic

theorem mul_L_of_eigen {X : Matrix ι ι ℂ} {c d : ι} {μ : ℂ} (h : X *ᵥ w K c d = μ • w K c d) :
    X * L K c d = μ • L K c d := by
  ext r r'
  have hr := congrFun h r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hr
  simp only [Matrix.mul_apply, L, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∑ s, X r s * ((Fintype.card ι : ℂ)⁻¹ * (w K c d s * conj (w K c d r')))
      = (Fintype.card ι : ℂ)⁻¹ * conj (w K c d r') * ∑ s, X r s * w K c d s := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    _ = μ * ((Fintype.card ι : ℂ)⁻¹ * (w K c d r * conj (w K c d r'))) := by rw [hr]; ring

theorem hs_smul_right (Y Z : Matrix ι ι ℂ) (a : ℂ) : hs Y (a • Z) = a * hs Y Z := by
  simp only [hs, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem hs_sum_right {κ : Type} (s : Finset κ) (Y : Matrix ι ι ℂ) (Z : κ → Matrix ι ι ℂ) :
    hs Y (∑ c ∈ s, Z c) = ∑ c ∈ s, hs Y (Z c) := by
  simp only [hs, Matrix.sum_apply, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

theorem trace_mul_conjTranspose_eq_hs (A Y : Matrix ι ι ℂ) : (A * Yᴴ).trace = hs Y A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, hs]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Generic

section

variable (hK : K.IsHadamard) [Nonempty ι]
include hK

/-- A matrix with every quotient as an eigenvector is fixed by every pinching. -/
theorem pinch_of_mem {X : Matrix ι ι ℂ} (hX : X ∈ QuotientEigen K) (c : ι) :
    pinch K c X = X := by
  choose μ hμ using hX c
  have hXL : ∀ d, X * L K c d = μ d • L K c d := fun d => mul_L_of_eigen (hμ d)
  have hLXL : ∀ d, L K c d * X * L K c d = μ d • L K c d := by
    intro d
    rw [Matrix.mul_assoc, hXL, Matrix.mul_smul, l_mul_L hK]; simp only [↓reduceIte]
  have hsum : X = ∑ d, μ d • L K c d := by
    calc X = X * ∑ d, L K c d := by rw [sum_L hK, Matrix.mul_one]
      _ = ∑ d, μ d • L K c d := by rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun d _ => hXL d
  unfold pinch
  rw [Finset.sum_congr rfl fun d _ => hLXL d, ← hsum]

/-- The limit `Π` fixes every matrix with every quotient as an eigenvector. -/
theorem piMat_of_mem {X : Matrix ι ι ℂ} (hX : X ∈ QuotientEigen K) : piMat hK X = X := by
  have hfix : (channel hK).op (vec X) = vec X :=
    ((channel hK).fixed_iff _).mpr fun c => by
      simp only [channel, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        LinearEquiv.symm_apply_apply]
      exact congrArg vec (pinch_of_mem hK hX c)
  unfold piMat
  rw [(channel hK).proj_of_fixed hfix, LinearEquiv.symm_apply_apply]

/-- `⟨Y, Φ Z⟩ = ⟨Y, Z⟩` for `Y` with every quotient as an eigenvector. -/
theorem hs_phi_of_mem {Y : Matrix ι ι ℂ} (hY : Y ∈ QuotientEigen K) (Z : Matrix ι ι ℂ) :
    hs Y (phi K Z) = hs Y Z := by
  unfold phi
  rw [hs_smul_right, hs_sum_right]
  have : ∀ c, hs Y (pinch K c Z) = hs Y Z := fun c => by
    rw [← hs_pinch, pinch_of_mem hK hY]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK)),
    one_mul]

theorem hs_piMat_of_mem {Y : Matrix ι ι ℂ} (hY : Y ∈ QuotientEigen K) (X : Matrix ι ι ℂ) :
    hs Y (piMat hK X) = hs Y X := by
  have hit : ∀ j, hs Y ((phi K)^[j] X) = hs Y X := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hs_phi_of_mem hK hY, ih]
  have hcl : IsClosed {Z : Matrix ι ι ℂ | hs Y Z = hs Y X} := by
    refine isClosed_eq ?_ continuous_const
    unfold hs
    fun_prop
  exact piMat_mem_of_closed hK hcl X fun j _ => hit j

end

/-- **Lemma 28.3 (the limit of the averaging map).** For every Hadamard factor `K` the powers
`Φ^j` converge to a linear map `Π`, which is the orthogonal projection, for the inner product
`⟨X, X'⟩ = tr(X X'ᴴ)`, onto the space of the matrices that have every quotient `q_{cc'}` of two
columns of `K` as an eigenvector: `Π X` lies in that space, `Π` is the identity on it, and
`X − Π X` is orthogonal to it. Parts (ii) and (iii) of Lemma 28.2 hold for `Π`: it preserves the
trace, positive semidefiniteness and nonnegativity of the entries, every diagonal entry of `Π X`
is `tr X / m` and every row of `Π X` has the sum `1ᵀ X 1 / m`. -/
theorem lemma_28_3 (hK : K.IsHadamard) [Nonempty ι] :
    ∃ T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ,
      (∀ X, Filter.Tendsto (fun j => (phi K)^[j] X) Filter.atTop (nhds (T X))) ∧
      (∀ X, T X ∈ QuotientEigen K) ∧
      (∀ X ∈ QuotientEigen K, T X = X) ∧
      (∀ X, ∀ Y ∈ QuotientEigen K, ((X - T X) * Yᴴ).trace = 0) ∧
      (∀ X, (T X).trace = X.trace) ∧
      (∀ X, X.PosSemidef → (T X).PosSemidef) ∧
      (∀ X, (∀ s s', 0 ≤ X s s') → ∀ r r', 0 ≤ T X r r') ∧
      (∀ X r, T X r r = (Fintype.card ι : ℂ)⁻¹ * X.trace) ∧
      (∀ X r, ∑ r', T X r r' = (Fintype.card ι : ℂ)⁻¹ * ∑ s, ∑ s', X s s') := by
  let T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    vec.symm.toLinearMap ∘ₗ (channel hK).proj ∘ₗ vec.toLinearMap
  have hT : ∀ X, T X = piMat hK X := fun X => rfl
  refine ⟨T, fun X => ?_, fun X => ?_, fun X hX => ?_, fun X Y hY => ?_, fun X => ?_,
    fun X hX => ?_, fun X hX => ?_, fun X r => ?_, fun X r => ?_⟩ <;> simp only [hT]
  · exact piMat_tendsto hK X
  · exact fun c c' => piMat_mulVec_w hK X c c'
  · exact piMat_of_mem hK hX
  · rw [trace_mul_conjTranspose_eq_hs]
    have : hs Y (X - piMat hK X) = hs Y X - hs Y (piMat hK X) := by
      simp only [hs, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [this, hs_piMat_of_mem hK hY, sub_self]
  · exact piMat_trace hK X
  · exact piMat_posSemidef hK hX
  · exact piMat_nonneg hK hX
  · exact piMat_diag hK X r
  · exact piMat_rowSum hK X r

end SymPlGH.Hardness.Sorted.Channel
