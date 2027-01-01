module

public import SymPlGH.Hardness.Sorted.PumpChannel

/-!
# The limit of the averaging map (Lemma 28.3)

For a Hadamard matrix `K` (the Hadamard factor) the powers of the averaging
map `Φ` converge to a linear map `Π`, which is the orthogonal projection, for
the Hilbert–Schmidt inner product, onto the space of the matrices that have
every quotient `q_cc'` of two columns of `K` as an eigenvector; and `Π`
preserves the trace, positive semidefiniteness and nonnegative real entries,
has the diagonal `tr X / m` and the row sums `1ᵀ X 1 / m` (parts (ii) and
(iii) of Lemma 28.2).

The quotient `q_cc'(a) = K(a, c) conj K(a, c')` is `w K c c'` of the library,
and the Hilbert–Schmidt pairing `hs X Y = ∑ conj X(r, r') Y(r, r')` is the
complex conjugate of the inner product `tr(X conj(Y)ᵀ)` of the paper.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.AveragingLimit

open SymPlGH.Hardness.Sorted.Channel
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {C : Type*} [Fintype C] (A : ProjectionAverage C E)

/-- The limit projection is self-adjoint. -/
theorem inner_proj_left (x y : E) : ⟪A.proj x, y⟫_ℂ = ⟪x, A.proj y⟫_ℂ := by
  rw [ProjectionAverage.proj_apply, ProjectionAverage.proj_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  · simp

end Abstract

section Concrete

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- The matrices having every quotient of two columns of `K` as an eigenvector. -/
def EigenAll (K : Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Prop :=
  ∀ c d, ∃ μ : ℂ, X *ᵥ w K c d = μ • w K c d

variable (hK : K.IsHadamard) [Nonempty ι]
include hK

/-- A matrix having every quotient of two columns as an eigenvector is fixed by
every pinching. -/
theorem pinch_of_eigenAll {X : Matrix ι ι ℂ} (hX : EigenAll K X) (c : ι) : pinch K c X = X := by
  choose μ hμ using hX
  have XL : ∀ d, X * L K c d = μ c d • L K c d := by
    intro d
    ext r r'
    have h := congrFun (hμ c d) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [Matrix.mul_apply, L, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have e : ∑ s, X r s * ((Fintype.card ι : ℂ)⁻¹ * (w K c d s * conj (w K c d r'))) =
        (Fintype.card ι : ℂ)⁻¹ * conj (w K c d r') * ∑ s, X r s * w K c d s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_; ring
    rw [e, h]; ring
  have : pinch K c X = ∑ d, X * L K c d := by
    unfold pinch
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.mul_assoc, XL, Matrix.mul_smul, l_mul_L hK]
    simp
  rw [this, ← Matrix.mul_sum, sum_L hK, Matrix.mul_one]

/-- A matrix having every quotient of two columns as an eigenvector is fixed by `Π`. -/
theorem piMat_of_eigenAll {X : Matrix ι ι ℂ} (hX : EigenAll K X) : piMat hK X = X := by
  have hfix : (channel hK).op (vec X) = vec X := by
    rw [ProjectionAverage.fixed_iff]
    intro c
    simp only [channel, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    exact congrArg vec (pinch_of_eigenAll hK hX c)
  unfold piMat
  rw [(channel hK).proj_of_fixed hfix, LinearEquiv.symm_apply_apply]

/-- `X - Π X` is orthogonal to every matrix having every quotient as an eigenvector. -/
theorem hs_sub_piMat {X Y : Matrix ι ι ℂ} (hY : EigenAll K Y) : hs (X - piMat hK X) Y = 0 := by
  rw [← piMat_of_eigenAll hK hY, ← inner_vec, map_sub, piMat, piMat,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, inner_sub_left,
    inner_proj_left, (channel hK).proj_proj, sub_self]

end Concrete

/-- **Lemma 28.3** (the limit of the averaging map). For every Hadamard matrix
`K` the powers `Φʲ` converge to a linear map `Π`, which is the orthogonal
projection, for the Hilbert–Schmidt inner product, onto the space of the
matrices having every quotient `q_cc'` of two columns of `K` as an eigenvector:
its image lies in that space, it fixes every matrix of the space, and `X - Π X`
is orthogonal to the space. Parts (ii) and (iii) of Lemma 28.2 hold for `Π`:
it preserves the trace, positive semidefiniteness and real nonnegative entries,
every diagonal entry of `Π X` is `tr X / m` and every row of `Π X` sums to
`1ᵀ X 1 / m`. -/
theorem lemma_28_3 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : Matrix ι ι ℂ}
    (hK : K.IsHadamard) :
    ∃ Pi' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ,
      (∀ X, Filter.Tendsto (fun j => (phi K)^[j] X) Filter.atTop (nhds (Pi' X))) ∧
      (∀ X, EigenAll K (Pi' X)) ∧
      (∀ X, EigenAll K X → Pi' X = X) ∧
      (∀ X Y, EigenAll K Y → hs (X - Pi' X) Y = 0) ∧
      (∀ X, (Pi' X).trace = X.trace) ∧
      (∀ X, X.PosSemidef → (Pi' X).PosSemidef) ∧
      (∀ X, (∀ s s', 0 ≤ X s s') → ∀ r r', 0 ≤ Pi' X r r') ∧
      (∀ X r, Pi' X r r = (Fintype.card ι : ℂ)⁻¹ * X.trace) ∧
      (∀ X r, ∑ r', Pi' X r r' = (Fintype.card ι : ℂ)⁻¹ * ∑ s, ∑ s', X s s') := by
  let Pi' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    vec.symm.toLinearMap ∘ₗ (channel hK).proj ∘ₗ vec.toLinearMap
  have hPi' : ∀ X, Pi' X = piMat hK X := fun X => rfl
  refine ⟨Pi', fun X => ?_, fun X c d => ?_, fun X hX => ?_, fun X Y hY => ?_, fun X => ?_,
    fun X hX => ?_, fun X hX r r' => ?_, fun X r => ?_, fun X r => ?_⟩ <;> simp only [hPi']
  · exact piMat_tendsto hK X
  · exact piMat_mulVec_w hK X c d
  · exact piMat_of_eigenAll hK hX
  · exact hs_sub_piMat hK hY
  · exact piMat_trace hK X
  · exact piMat_posSemidef hK hX
  · exact piMat_nonneg hK hX r r'
  · exact piMat_diag hK X r
  · exact piMat_rowSum hK X r

end SymPlGH.Paper.AveragingLimit
