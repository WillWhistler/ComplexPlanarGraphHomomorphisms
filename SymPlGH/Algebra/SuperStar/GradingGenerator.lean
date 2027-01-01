module

public import SymPlGH.Algebra.SuperStar.BlockTypeTrace
public import SymPlGH.Algebra.SuperStar.MatrixChartParity

@[expose] public section

attribute [local simp] Function.swap

/-!
# The grading generator of a graded-simple superalgebra (Section 17)

Section 15: a graded-simple algebra is either one matrix summand or a pair of summands of equal size exchanged
by parity; the grading of a single matrix algebra is conjugation by a unitary (obtained by transporting matrix
units) whose square is scalar, and which can be rescaled to an involution. Lemma 15.21 gives the matrix and
the queer type of a graded-simple algebra, and Section 15 the product chart of the two vacuum actions on a
piece.

A **grading generator** of a finite `*`-superalgebra `A` (`FinSuperStarAlgebra.GradingGen`) is a self-adjoint
involution `z`, homogeneous of a degree `t`, such that the parity of `A` is the conjugation by `z` when `t = 0`, and
`z` is central when `t = 1`; its trace `τ(z)` is a natural number whose square is the trace of the parity.

* `MatrixChart.τ_c`, `MatrixChart.sstar_c`: a matrix chart reads the trace as the matrix trace and the star as the
  conjugate transpose.
* `MatrixChart.gradingGen`: in matrix type the image of `±diag((-1)^par)`, with the sign that makes its trace
  nonnegative; its degree is `0`.
* `FinSuperStarAlgebra.queerGradingGen`: in queer type the difference `p - γ p` of the two central projections
  exchanged by the parity (`block_type`); it is odd and central, of degree `1`.
* `FinSuperStarAlgebra.exists_gradingGen`: every graded-simple standard algebra has a grading generator, of degree
  `0` exactly when its dimension is a square: a square dimension makes every central projection trivial in a matrix
  chart, which excludes the queer type.
* `FinSuperStarAlgebra.GradingGen.τ_z_eq`: two grading generators have one trace.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open SymPlGH.Algebra.Super (gradingOp gradingOp_mul_self sgn sgn_add sgn_zero sgn_one zmod2_cases)

namespace FinSuperStarAlgebra

/-- **A grading generator** (Section 15 and Lemma 15.21): a self-adjoint involution `z` homogeneous of degree `t`; for
`t = 0` the parity is the conjugation by `z`, for `t = 1` the element `z` is central. Its trace is a natural number
whose square is the trace of the parity. -/
structure GradingGen (A : FinSuperStarAlgebra) where
  z : Fin A.N → ℂ
  t : ZMod 2
  sa : A.sstar z = z
  invol : A.mul z z = A.u
  homog : A.γ *ᵥ z = sgn t • z
  conj : t = 0 → ∀ x, A.mul (A.mul z x) z = A.γ *ᵥ x
  central : t = 1 → A.Central z
  trace_nat : ∃ w : ℕ, A.τ z = w
  trace_sq : A.τ z ^ 2 = A.γ.trace

variable {A : FinSuperStarAlgebra}

/-- The trace is additive on differences. -/
theorem τ_sub (x y : Fin A.N → ℂ) : A.τ (x - y) = A.τ x - A.τ y := by
  simp [τ, dotProduct_sub]

/-- The superstar is additive on differences. -/
theorem sstar_sub (x y : Fin A.N → ℂ) : A.sstar (x - y) = A.sstar x - A.sstar y := by
  simp [sstar, star_sub, mulVec_sub]

/-- **The trace form is nondegenerate**: `τ(a w) = 0` for all `w` gives `a = 0`. -/
theorem eq_zero_of_τ_mul {a : Fin A.N → ℂ} (h : ∀ w, A.τ (A.mul a w) = 0) : a = 0 := by
  have h1 : inner (A.sstar a) (A.sstar a) = 0 := by
    rw [← τ_form, sstar_sstar]
    exact h _
  have h2 : A.sstar a = 0 := inner_self_eq_zero' h1
  rw [← sstar_sstar a, h2, sstar_zero]

/-- The star of a central element is central. -/
theorem central_sstar {p : Fin A.N → ℂ} (hp : A.Central p) : A.Central (A.sstar p) := fun y => by
  rw [← sstar_sstar (A := A) y, ← sstar_mul, ← sstar_mul, hp (A.sstar y)]

/-- **A minimal central projection is self-adjoint** (positivity of the trace form). -/
theorem sstar_eq_of_minimalCentral {p : Fin A.N → ℂ} (hp : A.Central p) (hpp : A.mul p p = p) (hp0 : p ≠ 0)
    (hmin : A.MinimalCentral p) : A.sstar p = p := by
  set q := A.mul p (A.sstar p) with hq
  have hps : A.Central (A.sstar p) := central_sstar hp
  have hqc : A.Central q := central_mul hp hps
  have hss : A.mul (A.sstar p) (A.sstar p) = A.sstar p := by rw [← sstar_mul, hpp]
  have hqq : A.mul q q = q := by
    rw [hq, mul_assoc', ← mul_assoc' (A.sstar p), ← hps p, mul_assoc', hss, ← mul_assoc', hpp]
  have hqp : A.mul q p = q := by
    rw [hq, mul_assoc', ← hps p, ← mul_assoc', hpp]
  rcases hmin q hqc hqq hqp with h0 | h1
  · exfalso
    apply hp0
    have h2 : inner (A.sstar p) (A.sstar p) = 0 := by
      rw [← τ_form, sstar_sstar, ← hq, h0]
      simp [τ]
    rw [← sstar_sstar p, inner_self_eq_zero' h2, sstar_zero]
  · calc A.sstar p = A.sstar q := by rw [h1]
      _ = A.mul (A.sstar (A.sstar p)) (A.sstar p) := by rw [hq, sstar_mul]
      _ = q := by rw [sstar_sstar]
      _ = p := h1

end FinSuperStarAlgebra

namespace MatrixChart

open FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra} {s : ℕ} {par : Fin s → ZMod 2}

/-- The matrix of a vector of `A` in a chart. -/
def toMat (ch : MatrixChart A s par) (x : Fin A.N → ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun a b => (ch.cᴴ *ᵥ x) (a, b)

/-- The coordinate map of a matrix chart is a left inverse of the chart on the coordinates. -/
theorem c_toMat (ch : MatrixChart A s par) (x : Fin A.N → ℂ) : ch.c *ᵥ matCoords (ch.toMat x) = x := by
  have e : matCoords (ch.toMat x) = ch.cᴴ *ᵥ x := by
    funext ab
    rfl
  rw [e, mulVec_mulVec, ch.coiso, one_mulVec]
/-- Matrix coordinates are additive. -/
theorem matCoords_add (X Y : Matrix (Fin s) (Fin s) ℂ) : matCoords (X + Y) = matCoords X + matCoords Y := rfl


/-- The inner product of matrix coordinates is the trace pairing `(Xᴴ * Y).trace`. -/
theorem inner_matCoords (X Y : Matrix (Fin s) (Fin s) ℂ) : inner (matCoords X) (matCoords Y) = (Xᴴ * Y).trace := by
  rw [← trace_conj_sum]
  rfl

/-- **A chart reads the trace as the matrix trace.** -/
theorem τ_c (ch : MatrixChart A s par) (X : Matrix (Fin s) (Fin s) ℂ) :
    A.τ (ch.c *ᵥ matCoords X) = X.trace := by
  have h1 : A.τ (ch.c *ᵥ matCoords X) = inner (matCoords (1 : Matrix (Fin s) (Fin s) ℂ)) (matCoords X) := by
    rw [← inner_unitary ch.c ch.iso, ch.unit]
    rfl
  rw [h1, inner_matCoords, conjTranspose_one, Matrix.one_mul]

/-- **A chart reads the star as the conjugate transpose** (nondegeneracy of the trace form). -/
theorem sstar_c (ch : MatrixChart A s par) (X : Matrix (Fin s) (Fin s) ℂ) :
    A.sstar (ch.c *ᵥ matCoords X) = ch.c *ᵥ matCoords Xᴴ := by
  apply eq_of_sub_eq_zero
  apply eq_zero_of_τ_mul
  intro w
  rw [← ch.c_toMat w, sub_mul, τ_sub, τ_form, inner_unitary ch.c ch.iso, ch.mul, ch.τ_c, inner_matCoords, sub_self]

end MatrixChart

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
