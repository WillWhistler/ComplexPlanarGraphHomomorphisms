module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestKeep
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.CentralIdem

@[expose] public section

attribute [local simp] Function.swap

/-!
# The component of the reading reads the grams of the cap order

Lemma 15.17 (the endomorphisms of the unit in the linear verification category form a
finite-dimensional commutative *-algebra of central elements of `R`; the component `e` is a simple component),
Lemma 15.23 (the squared norm of `t_(j+1)(z)` is the trace of the tree density times the cup-system density, a scalar
on the component).

Let `T = f m` be the record state of a flat tree state `m` read on every letter followed by the prefix `f` of depth `n`
of a cap system, both of top label `1`, and `g` its gram, a central element. For every central `z` the weighted trace
of the cut gram is the weighted trace of the pairing of the two densities, `tr(L_{e g} L_z) = tr(D_f (z D_m))`
(`trace_cut_gram` with the cut by `z` carried along). Both densities are actions of actual states: the tree density
`D_m = act(y_m)`, and the density of the prefix `D_f = act(a y)` (the prefix density statement). So the weighted trace
is `tr(z ((a y)^* y_m))` (`trace_act_adj_ocut_act`), and `(a y)^* y_m` is an endomorphism of the unit, a scalar `c` on
the component (`unit_scalar`). A central element is determined by its weighted traces (`eq_of_trace_leftMul_central`,
trace positivity), so `e g = c e`; at a component reading the block of the reading, `c = ζ_α(g)`
(`prod_comp_gramValue_eq`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open RecordDatum Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **A central element is determined by its weighted traces**: if `tr(L_x L_z) = tr(L_y L_z)` for every central `z`,
the central elements `x` and `y` are equal (take `z = (x - y)^♯`; trace positivity). -/
theorem eq_of_trace_leftMul_central {x y : R.Reg → L.K} (hx : R.IsCentral x) (hy : R.IsCentral y)
    (h : ∀ z, R.IsCentral z →
      Matrix.trace (R.leftMul x * R.leftMul z) = Matrix.trace (R.leftMul y * R.leftMul z)) :
    x = y := by
  have hd : R.IsCentral (x - y) := R.isCentral_sub hx hy
  have hsub : R.leftMul (x - y) = R.leftMul x - R.leftMul y := by
    ext i b
    simp [leftMul_apply, mul_sub, Finset.sum_sub_distrib]
  have h0 : Matrix.trace (R.adj (R.leftMul (x - y)) * R.leftMul (x - y)) = 0 := by
    rw [Matrix.trace_mul_comm, adj_leftMul' laws, hsub, Matrix.sub_mul, Matrix.trace_sub,
      h _ (R.star_central laws hd), sub_self]
  have hL : R.leftMul (x - y) = 0 := eq_zero_of_trace_adj_mul_self laws _ h0
  have hxy : x - y = 0 := by
    apply leftMul_injective laws
    rw [hL, leftMul_zero]
  exact sub_eq_zero.mp hxy

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

variable (Kc : V.CapKeyTableP) (Ec : V.CapParityTable)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
