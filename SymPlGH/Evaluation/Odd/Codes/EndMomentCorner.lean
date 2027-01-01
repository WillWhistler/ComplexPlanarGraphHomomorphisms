module

public import SymPlGH.Evaluation.Odd.Codes.EndMomentChannel

/-!
# The total moment of the passed centre as a compressed trace (Section 15)

See Section 15.

On a chart `R U` with `Uᴴ U = 1` and `Rᴴ R U = U` whose columns are fixed by the resolution of the pins and whose image
has dimension the sum of the squared pin traces, the range of the channel lies in the span of the chart
(`range_on_chart`); so if the channel carries the chart to `R D U`, the total moment `Σ_z |tr A_z|²` is the compressed
trace `tr (Uᴴ D U)` (`trace_channel_corner`), and the channel identity on the raw columns gives that hypothesis
(`channel_columns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Codes
open Matrix
open scoped Kronecker
namespace EndMoment

variable {V Z I P H : Type} [Fintype V] [DecidableEq V] [Fintype Z] [Fintype I] [Fintype P]
  [Fintype H] [DecidableEq H]

/-- If `E` is an idempotent of trace `card H` fixing `U` and absorbing `K`, with `W * U = 1`, then
    `U * W * K = K`. -/
theorem range_on_chart {J : Type} [Fintype J] [DecidableEq J] (U : Matrix J H ℂ) (W : Matrix H J ℂ)
    (E K : Matrix J J ℂ) (hi : W * U = 1)
    (he : E * E = E) (heu : E * U = U) (ht : E.trace = (Fintype.card H : ℂ))
    (hk : E * K = K) :
    U * W * K = K := by
  have hwu : U * W * U = U := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  have h1 : E * (U * W * E) = U * W * E := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, heu]
  have h2 : U * W * E * E = U * W * E := by rw [Matrix.mul_assoc, he]
  have h3 : U * W * E * U = U := by rw [Matrix.mul_assoc, heu, hwu]
  have hh : U * W * E * (U * W * E) = U * W * E := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3]
  have hz : (E - U * W * E) * (E - U * W * E) = E - U * W * E := by
    rw [sub_mul, mul_sub, mul_sub, he, h1, h2, hh, sub_self, sub_zero]
  have eq : E = U * W * E := by
    apply sub_eq_zero.mp
    by_contra hn
    apply FrobCode.trace_ne_zero_of_idem hz hn
    rw [Matrix.trace_sub, ht, Matrix.trace_mul_cycle, heu, Matrix.trace_mul_comm, hi, Matrix.trace_one, sub_self]
  exact by
    calc _ = U * W * (E * K) := by rw [hk]
         _ = K := by rw [← Matrix.mul_assoc, ← eq, hk]

/-- The total moment of the passed centre as a trace compressed to a corner of the chart
    (Lemma 15.17). -/
theorem trace_channel_corner {J : Type} [Fintype J] (A : Z → Matrix V V ℂ) (Q : P → Matrix V V ℂ)
    (hq : ∀ p, (Q p)ᴴ = Q p) (hs : ∑ p, Q p = 1)
    (hi : ∀ p, Q p * Q p = Q p) (ho : ∀ p r, p ≠ r → Q p * Q r = 0)
    (R : Matrix (V × V) J ℂ) (U : Matrix J H ℂ) (D : Matrix J J ℂ)
    (hU : Uᴴ * U = 1) (hR : Rᴴ * R * U = U)
    (ht : ∑ p, star (Q p).trace * (Q p).trace = (Fintype.card H : ℂ))
    (X : H → Matrix V V ℂ) (hv : ∀ h, (R * U).col h = (X h).vec)
    (hp : ∀ h p, Q p * X h = X h * Q p)
    (hc : ∀ B p, Q p * channel A B = channel A B * Q p)
    (hD : superMat A * (R * U) = R * D * U) :
    ∑ z, star (A z).trace * (A z).trace = (Uᴴ * D * U).trace := by
  have hw : Uᴴ * Rᴴ * R = Uᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using congrArg Matrix.conjTranspose hR
  have hwu : Uᴴ * Rᴴ * (R * U) = 1 := by rw [← Matrix.mul_assoc, hw, hU]
  have h : R * U * (Uᴴ * Rᴴ) * superMat A = superMat A := by
    refine range_on_chart _ _ (superMat Q) _ hwu (super_idem Q hq hi ho) ?_
      ((super_trace Q).trans ht) ?_
    · apply Matrix.ext_of_mulVec_single
      intro h
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hv, super_apply, super_fix Q hq hs hi _ (hp h)]
    · apply Matrix.mulVec_injective
      funext v
      obtain ⟨B, rfl⟩ := (Matrix.vec_bijective (m := V) (n := V) (R := ℂ)).2 v
      rw [← Matrix.mulVec_mulVec, super_apply, super_apply, super_fix Q hq hs hi _ (hc B)]
  rw [← super_trace, ← h, Matrix.trace_mul_cycle, hD, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw]

/-- If the channel acts on the columns `X j` by the matrix `D`, the superoperator acts on `R * U`
    as `R * D * U`. -/
theorem channel_columns {J : Type} [Fintype J] [DecidableEq J] (A : Z → Matrix V V ℂ)
    (X : J → Matrix V V ℂ) (D : Matrix J J ℂ) (U : Matrix J H ℂ)
    (R : Matrix (V × V) J ℂ) (hR : ∀ j, R.col j = (X j).vec)
    (hD : ∀ j, channel A (X j) = ∑ k, D k j • X k) :
    superMat A * (R * U) = R * D * U := by
  rw [← Matrix.mul_assoc]
  refine congrArg (· * _) ?_
  apply Matrix.ext_of_mulVec_single
  intro h
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hR, super_apply, hD, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one, vec_sum]
  funext j
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun g _ => ?_
  change D g h * (X g).vec j = R.col g j * D g h
  rw [hR, mul_comm]

end EndMoment
end SymPlGH.Evaluation.Odd.Codes
