module

public import SymPlGH.Algebra.SuperStar.MatrixChartParity
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The even loop of a finite `*`-superalgebra

Lemma 15.17 (the graded-simple blocks of the vacuum in `ω`, the loop `μ μ^*` of the
special product), Section 15 (positive bends carry no parity weight, so the curl formed with
them is the parity).

The coordinates of a finite `*`-superalgebra `A` are orthonormal for its trace form, so the adjoint of the
product `μ` is the conjugate transpose `mᴴ`. The **even loop** `μ (P₊ ⊗ 1) μ^*`, with `P₊ = (1 + γ)/2` the
projection onto the even part, is `FinSuperStarAlgebra.evenLoop A`. In a matrix chart of `A` with parities `par`
of `ℂ^s` (`MatrixChart`) the product is the matrix product (`MatrixChart.conj_m`) and the even loop is diagonal
on the matrix units, `E_ab ↦ #{l | par l = par a} E_ab` (`MatrixChart.conj_evenLoop`): it is the left
multiplication by the diagonal matrix with `p` on the even rows and `q` on the odd rows, `(p | q)` the graded
dimension of the spin space, since `μ^*(x) = Σ_(a,b) E_ab ⊗ E_ba x` and the even part keeps the terms with
`|a| = |b|`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open SymPlGH.Algebra.Super (sgn sgn_zero sgn_one zmod2_cases)
open scoped Kronecker

namespace FinSuperStarAlgebra

end FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra} {s : ℕ} {par : Fin s → ZMod 2}

/-- The tensor product of two coordinate vectors is a coordinate vector. -/
theorem vecTensor_single_one {m n : Type} [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    vecTensor (Pi.single i (1 : ℂ)) (Pi.single j 1) = Pi.single (i, j) 1 := by
  funext k
  obtain ⟨k₁, k₂⟩ := k
  simp only [vecTensor, Pi.single_apply, Prod.mk.injEq]
  by_cases h₁ : k₁ = i <;> by_cases h₂ : k₂ = j <;> simp [h₁, h₂]

namespace MatrixChart

/-- The Kronecker square of the chart's coisometry is a coisometry. -/
theorem kron_coiso (ch : MatrixChart A s par) : (ch.c ⊗ₖ ch.c) * (ch.c ⊗ₖ ch.c)ᴴ = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ch.coiso, one_kronecker_one]

/-- The Kronecker square of the chart isometry is an isometry. -/
theorem kron_iso (ch : MatrixChart A s par) : (ch.c ⊗ₖ ch.c)ᴴ * (ch.c ⊗ₖ ch.c) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ch.iso, one_kronecker_one]

end MatrixChart

end SymPlGH.Algebra.SuperStar
