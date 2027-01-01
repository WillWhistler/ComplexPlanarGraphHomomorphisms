module

public import SymPlGH.Evaluation.Odd.Record.VerificationComponent

/-!
# The trace of a verification component is nonzero

Lemma 15.17 (the positive traces of actual projections on neutral objects are one scalar at
every simple block of R under h; both traces of a morphism are endomorphisms of the unit, hence
scalars on the component, and they agree).

Two closures of a map on a component `e` are multiples `c₁ e`, `c₂ e` of `e` (the endomorphisms of the unit
are scalars there); their equal traces give `c₁ = c₂` once the trace of `L_e` is nonzero. For a nonzero
self-adjoint idempotent `e` of the reference algebra, `L_e` is an orthogonal projection, so its trace is
`tr(L_e^* L_e) ≠ 0` (`trace_leftMul_ne_zero`). A component with `ζ_α(e) = 1` is nonzero
(`ne_zero_of_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
open scoped ComplexOrder in
/-- **The trace of the left multiplication by a nonzero self-adjoint idempotent is nonzero.** -/
theorem trace_leftMul_ne_zero {z : R.Reg → L.K} (hzz : R.prod z z = z) (hzs : R.star z = z) (hz0 : z ≠ 0) :
    (R.leftMul z).trace ≠ 0 := by
  intro h
  have hL : R.adj (R.leftMul z) * R.leftMul z = R.leftMul z := by
    rw [adj_leftMul' laws, hzs, leftMul_mul_leftMul laws, hzz]
  have hc : ((R.leftMul z).map L.complexEmbedding)ᴴ * (R.leftMul z).map L.complexEmbedding =
      (R.adj (R.leftMul z) * R.leftMul z).map L.complexEmbedding := by
    ext i j
    simp [Matrix.mul_apply, RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]
  have ht : (((R.leftMul z).map L.complexEmbedding)ᴴ * (R.leftMul z).map L.complexEmbedding).trace = 0 := by
    rw [hc, hL, Matrix.trace, ← map_zero L.complexEmbedding, ← h, Matrix.trace, map_sum]
    rfl
  have h0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht
  have hLz : R.leftMul z = 0 := by
    ext i j
    have := congrFun (congrFun h0 i) j
    simpa using this
  apply hz0
  rw [← leftMul_mulVec_unit laws z, hLz, Matrix.zero_mulVec]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
