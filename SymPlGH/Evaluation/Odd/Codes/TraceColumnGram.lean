module

public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws

/-!
# Trace columns of a cut in the image of an action with a projected Gram (Lemma 15.17 and Section 13)

Lemma 15.17 (the passed points of the opened `J`), Lemma 15.17 (the powers rule),
Section 13.

Let `Q` be a multiplicative action of a code whose Hilbert–Schmidt Gram is `d P`, `tr(Q_hᴴ Q_k) = d P_(h k)`, with `P`
an orthogonal projection (by the powers rule `P` is the projection onto the complement of the kernel; no faithfulness
is assumed). For a self-adjoint idempotent `F = Σ_h u_h Q_h` in the image, the trace column
`b_k = conj tr(F Q_k) / d` is `P u` (`gramColumn_eq`), acts as `F` (`gramColumn_action`) and is idempotent in the
product of the code (`gramColumn_idem`): `b² − b` lies in the kernel, while `b²` is orthogonal to the kernel because
the kernel is a right ideal and `⟨z, b²⟩` is conjugate to `⟨b, z b^*⟩` (`FrobCode.star_m_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped ComplexOrder

namespace FrobCode

variable {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y] (Q : K.H → Matrix Y Y ℂ)
  (hmul : ∀ h h', Q h * Q h' = ∑ g, K.m g (h, h') • Q g)
  (P : Matrix K.H K.H ℂ) (d : ℂ) (hG : ∀ h k, ((Q h)ᴴ * Q k).trace = d * P h k)
  (hPP : P * P = P) (hPh : Pᴴ = P) (hd : d ≠ 0) (hstar : star d = d)

include hG in
/-- The trace of `Q_kᴴ` against a combination of the action is read through the Gram. -/
theorem gram_trace_comb (v : K.H → ℂ) (k : K.H) :
    ((Q k)ᴴ * ∑ h, v h • Q h).trace = d * ∑ h, P k h * v h := by
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [Matrix.mul_smul, Matrix.trace_smul, hG, smul_eq_mul]; ring

include hG hd in
/-- **The kernel of the Gram is the kernel of the action**: `Q(v) = 0` iff `P v = 0`. -/
theorem gram_kernel_iff (v : K.H → ℂ) : ∑ h, v h • Q h = 0 ↔ ∀ k, ∑ h, P k h * v h = 0 := by
  constructor
  · intro hv k
    have e := gram_trace_comb Q P d hG v k
    rw [hv, Matrix.mul_zero, Matrix.trace_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hd
  · intro hv
    apply (Matrix.trace_conjTranspose_mul_self_eq_zero_iff).mp
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, gram_trace_comb Q P d hG v k, hv k,
      mul_zero, smul_zero]

variable (F : Matrix Y Y ℂ) (u : K.H → ℂ) (hF : F = ∑ h, u h • Q h) (hFh : Fᴴ = F)

include hG hd hF hFh in
/-- **The trace column of a cut is `P u`.** -/
theorem gramColumn_eq (k : K.H) : star (F * Q k).trace / d = ∑ h, P k h * u h := by
  have e : star (F * Q k).trace = ((Q k)ᴴ * F).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hFh]
  rw [e, hF, gram_trace_comb Q P d hG u k, mul_div_cancel_left₀ _ hd]

include hG hPP hd hF hFh in
/-- **The trace column of a cut acts as the cut**: `Σ_k b_k Q_k = F`. -/
theorem gramColumn_action : ∑ k, (star (F * Q k).trace / d) • Q k = F := by
  simp only [gramColumn_eq Q P d hG hd F u hF hFh]
  have h0 := (gram_kernel_iff Q P d hG hd (fun k => (∑ h, P k h * u h) - u k)).mpr (fun k => by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e : ∑ c, P k c * ∑ h, P c h * u h = ∑ h, P k h * u h := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.sum_mul, ← Matrix.mul_apply, hPP]
    rw [e, sub_self])
  simp only [sub_smul, Finset.sum_sub_distrib] at h0
  rw [sub_eq_zero] at h0
  rw [h0, hF]

include hmul hG hPP hPh hd hF hFh in
/-- **The trace column of a cut in the image of an action with a projected Gram is idempotent** in the product of
the code. -/
theorem gramColumn_idem (hFF : F * F = F) :
    ∀ j, ∑ h, ∑ h₂, K.m j (h, h₂) * (star (F * Q h).trace / d) * (star (F * Q h₂).trace / d) =
      star (F * Q j).trace / d := by
  set b : K.H → ℂ := fun k => star (F * Q k).trace / d with hb
  have hbP : ∀ k, b k = ∑ h, P k h * u h := gramColumn_eq Q P d hG hd F u hF hFh
  have hQb : ∑ k, b k • Q k = F := gramColumn_action Q P d hG hPP hd F u hF hFh
  set bb : K.H → ℂ := fun j => ∑ h, ∑ h₂, K.m j (h, h₂) * b h * b h₂ with hbb
  -- the action of `b b` is `F`
  have hQbb : ∑ j, bb j • Q j = F := by
    rw [← hFF]
    conv_rhs => rw [← hQb]
    rw [Finset.sum_mul]
    simp only [hbb, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hmul, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun g _ => by ring_nf
  -- `P` fixes `b`, and `P (b b) = b`
  have hPb : ∀ k, ∑ h, P k h * b h = b k := by
    intro k
    simp only [hbP, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_mul, ← Matrix.mul_apply, hPP]
  have hPbb : ∀ k, ∑ h, P k h * bb h = b k := by
    intro k
    have e1 := gram_trace_comb Q P d hG bb k
    have e2 := gram_trace_comb Q P d hG b k
    rw [hQbb, ← hQb, e2] at e1
    rw [hPb] at e1
    exact (mul_left_cancel₀ hd e1).symm.trans rfl
  -- `w := b b − P (b b)` is in the kernel and orthogonal to `b b`
  set w : K.H → ℂ := fun k => bb k - b k with hw
  have hPw : ∀ k, ∑ h, P k h * w h = 0 := by
    intro k
    simp only [hw, mul_sub, Finset.sum_sub_distrib, hPbb, hPb, sub_self]
  have hQw : ∑ h, w h • Q h = 0 := (gram_kernel_iff Q P d hG hd w).mpr hPw
  -- the column `w b^*` is in the kernel
  set c : K.H → ℂ := fun i => ∑ h₂, K.cup i h₂ * star (b h₂) with hc
  set z : K.H → ℂ := fun h => ∑ k, ∑ i, K.m h (k, i) * w k * c i with hz
  have hQz : ∑ h, z h • Q h = 0 := by
    have e : ∑ h, z h • Q h = (∑ k, w k • Q k) * ∑ i, c i • Q i := by
      rw [Finset.sum_mul]
      simp only [hz, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hmul, Finset.smul_sum, smul_smul,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring_nf
    rw [e, hQw, Matrix.zero_mul]
  have hPz := (gram_kernel_iff Q P d hG hd z).mp hQz
  -- `⟨b, z⟩ = 0`
  have hbz : ∑ h, star (b h) * z h = 0 := by
    have e : ∑ h, star (b h) * z h = ∑ h, star (∑ k, P h k * b k) * z h := by
      simp only [hPb]
    rw [e]
    have e2 : ∀ h, star (∑ k, P h k * b k) = ∑ k, P k h * star (b k) := by
      intro h
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun hPh k) h
      rw [Matrix.conjTranspose_apply] at this
      rw [star_mul', this]
    simp only [e2, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have e3 : ∑ h, P k h * star (b k) * z h = star (b k) * ∑ h, P k h * z h := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [e3, hPz k, mul_zero]
  -- `⟨w, b b⟩` is the conjugate of `⟨b, z⟩`
  have hwbb : ∑ k, star (w k) * bb k = 0 := by
    have e : star (∑ k, star (w k) * bb k) = ∑ h, star (b h) * z h := by
      calc star (∑ k, star (w k) * bb k)
          = ∑ k, ∑ h, ∑ h₂, ∑ i, K.m h (k, i) * K.cup i h₂ * w k * star (b h) * star (b h₂) := by
            rw [star_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [star_mul', star_star, hbb]
            simp only [star_sum, star_mul', star_m_apply, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h₂ _ =>
              Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ h, ∑ k, ∑ h₂, ∑ i, K.m h (k, i) * K.cup i h₂ * w k * star (b h) * star (b h₂) :=
            Finset.sum_comm
        _ = ∑ h, ∑ k, ∑ i, ∑ h₂, K.m h (k, i) * K.cup i h₂ * w k * star (b h) * star (b h₂) :=
            Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ h, star (b h) * z h := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [hz, hc]
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun h₂ _ => by ring
    rw [hbz] at e
    exact star_eq_zero.mp e
  -- `⟨w, P (b b)⟩ = ⟨P w, b b⟩ = 0`, hence `⟨w, w⟩ = 0`
  have hwb : ∑ k, star (w k) * b k = 0 := by
    have e : ∑ k, star (w k) * b k = ∑ k, star (w k) * ∑ h, P k h * bb h := by simp only [hPbb]
    rw [e]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun h _ => ?_
    have e2 : ∑ k, star (w k) * (P k h * bb h) = star (∑ k, P h k * w k) * bb h := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun hPh k) h
      rw [Matrix.conjTranspose_apply] at this
      rw [star_mul', this]
      ring
    rw [e2, hPw h, star_zero, zero_mul]
  have hww : star w ⬝ᵥ w = 0 := by
    simp only [dotProduct, Pi.star_apply, hw, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ k, star (bb k - b k) * bb k = ∑ k, star (w k) * bb k := rfl
    have e2 : ∑ k, star (bb k - b k) * b k = ∑ k, star (w k) * b k := rfl
    rw [e1, e2, hwbb, hwb, sub_self]
  have hw0 := dotProduct_star_self_eq_zero.mp hww
  intro j
  exact sub_eq_zero.mp (congrFun hw0 j)

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
