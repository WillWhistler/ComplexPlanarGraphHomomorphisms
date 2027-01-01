module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockCounit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of the channel of the passed centre slices on the pin commutant (Section 15)

Lemma 15.17 (what passes a copy: the closure of the passed centre at the matched copy pairs with the
unit; frame coordinates for the trace).

For slices `A_z = Σ_i N_i S_iz` with coisometric rows `S` the channel `B ↦ Σ_z A_z B A_zᴴ` on a natural column is the
sum `Σ_(h,i) N_h C_hi N_iᴴ` (`EndMoment.unpass`, `EndMoment.pass_cut`). If a Hermitian `D` moves the slices by a
Hermitian matrix of coefficients, `D` commutes with every value of the channel (`EndMoment.pin_slide`). The trace of the
channel on all matrices is `Σ_z |tr A_z|²` (`EndMoment.super_trace`); on a chart of the pin commutant, whose columns are
fixed by the resolution of the pins and whose image has dimension the sum of the squared pin traces, the channel has the
same trace as its matrix on the chart (`EndMoment.trace_on_chart`, `EndMoment.trace_channel`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Codes
open Matrix
open scoped Kronecker
namespace EndMoment

variable {V Z I P H : Type} [Fintype V] [DecidableEq V] [Fintype Z] [Fintype I] [Fintype P]
  [Fintype H] [DecidableEq H]

/-- The completely positive map `B ↦ Σ_z A_z B A_zᴴ`. -/
def channel (A : Z → Matrix V V ℂ) (B : Matrix V V ℂ) := ∑ z, A z * B * (A z)ᴴ

/-- Under the orthonormality of the slices `S`, contracting the slices against `A` recovers the
    adjoint coefficients `N i`. -/
theorem unpass [DecidableEq I] (A : Z → Matrix V V ℂ) (N : I → Matrix V V ℂ) (S : I → Z → Matrix V V ℂ)
    (hA : ∀ z, A z = ∑ i, N i * S i z)
    (hs : ∀ i j, ∑ z, S i z * (S j z)ᴴ = if i = j then 1 else 0)
    (i : I) : ∑ z, S i z * (A z)ᴴ = (N i)ᴴ := by
  simp only [hA, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.mul_sum, ← Matrix.mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- The channel of `A` on `X` expands through the coefficients `N` and the natural transform `C` of
    the slices. -/
theorem pass_cut (A : Z → Matrix V V ℂ) (N : I → Matrix V V ℂ) (S : I → Z → Matrix V V ℂ)
    (hA : ∀ z, A z = ∑ i, N i * S i z) (hN : ∀ i, ∑ z, S i z * (A z)ᴴ = (N i)ᴴ)
    (X : Matrix V V ℂ) (C : I → I → Matrix V V ℂ)
    (hnat : ∀ h z, S h z * X = ∑ i, C h i * S i z) :
    channel A X = ∑ h, ∑ i, N h * C h i * (N i)ᴴ := by
  have e (z : Z) : A z * X = ∑ h, ∑ i, N h * C h i * S i z := by
    rw [hA, Finset.sum_mul]
    simp only [Matrix.mul_assoc, hnat, Finset.mul_sum]
  unfold channel
  simp only [e, Finset.sum_mul, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hN]

/-- A self-adjoint pin `D` commuting with the action of `A` up to a self-adjoint matrix commutes
    with the channel of `A`. -/
theorem pin_slide (A : Z → Matrix V V ℂ) (D : Matrix V V ℂ) (L : Matrix Z Z ℂ)
    (hd : Dᴴ = D) (hl : Lᴴ = L) (hm : ∀ z, D * A z = ∑ w, L w z • A w) (B : Matrix V V ℂ) :
    D * channel A B = channel A B * D := by
  have h (z : Z) : (A z)ᴴ * D = ∑ w, L z w • (A w)ᴴ := by
    have hw (w : Z) : star (L w z) = L z w := congrFun (congrFun hl z) w
    simpa only [conjTranspose_mul, hd, conjTranspose_sum, conjTranspose_smul, hw] using
      congrArg Matrix.conjTranspose (hm z)
  unfold channel
  simp only [Finset.mul_sum, ← Matrix.mul_assoc, hm, Finset.sum_mul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_assoc, h, Finset.mul_sum, Matrix.mul_smul]

/-- The superoperator matrix `Σ_z conj(A_z) ⊗ A_z` of the channel. -/
def superMat (A : Z → Matrix V V ℂ) : Matrix (V × V) (V × V) ℂ :=
  ∑ z, ((A z)ᴴ)ᵀ ⊗ₖ A z

/-- The superoperator matrix of `A` acts on vectorized matrices as the channel of `A`. -/
theorem super_apply (A : Z → Matrix V V ℂ) (X : Matrix V V ℂ) :
    superMat A *ᵥ X.vec = (channel A X).vec := by
  simp only [superMat, Matrix.sum_mulVec, kronecker_mulVec_vec, transpose_transpose, channel, vec_sum]

/-- The trace of the superoperator of `A` is the sum of the squared moduli of the traces of `A z`. -/
theorem super_trace (A : Z → Matrix V V ℂ) :
    (superMat A).trace = ∑ z, star (A z).trace * (A z).trace := by
  simp only [superMat, Matrix.trace_sum, trace_kronecker, trace_transpose, trace_conjTranspose]

/-- The channel of a partition of unity by projections fixes the matrices commuting with them. -/
theorem super_fix (Q : P → Matrix V V ℂ) (hq : ∀ p, (Q p)ᴴ = Q p) (hs : ∑ p, Q p = 1)
    (hi : ∀ p, Q p * Q p = Q p) (X : Matrix V V ℂ) (hc : ∀ p, Q p * X = X * Q p) :
    channel Q X = X := by
  simp only [channel, hq, hc, Matrix.mul_assoc, hi, ← Finset.mul_sum, hs, Matrix.mul_one]

/-- The superoperator of a family of orthogonal projections is idempotent. -/
theorem super_idem (Q : P → Matrix V V ℂ) (hq : ∀ p, (Q p)ᴴ = Q p)
    (hi : ∀ p, Q p * Q p = Q p) (ho : ∀ p r, p ≠ r → Q p * Q r = 0) :
    superMat Q * superMat Q = superMat Q := by
  classical
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨X, rfl⟩ := (Matrix.vec_bijective (m := V) (n := V) (R := ℂ)).2 x
  rw [← Matrix.mulVec_mulVec, super_apply, super_apply]
  congr 1
  unfold channel
  simp only [hq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp only [← Matrix.mul_assoc, hi]
    rw [Matrix.mul_assoc, hi]
  · intro r _ hr
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho p r (Ne.symm hr), zero_mul, zero_mul, zero_mul]
  · simp

end EndMoment
end SymPlGH.Evaluation.Odd.Codes
