module

public import SymPlGH.Evaluation.Odd.Fine.HostFlatClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# Closing a matrix on two legs by two cups of a standard Frobenius algebra is its trace (Lemma 15.17)

See Lemma 15.17.

For a special dagger Frobenius matrix algebra `(m, η)` whose unit has squared norm the dimension, the cup
`c = mᴴ η` reshapes to a symmetric unitary `D` (`cup_closure_trace`'s argument). Closing a matrix `E` on `X × X`
by one cup on each side, the left leg of `E` against the second leg of the first cup and the right leg against the
first leg of the second cup (the side-by-side closure of the positive partial trace), gives its trace:

* `pairCupMatrix`: the matrix `W` of two cups side by side on the closed pair;
* `unitary_pairClosure_trace`: for a unitary `D`, `Tr ((Dᵀ ⊗ D)ᴴ E (Dᵀ ⊗ D)) = Tr E`;
* `frobeniusPairClosure_trace`: **the same with the cup of a standard special dagger Frobenius algebra**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The matrix of two cups side by side**: `W_((j', k'), (i, l)) = c_(i j') c_(k' l)`, the first cup read with its
second leg and the second cup with its first leg on the closed pair. -/
def pairCupMatrix (c : Matrix (X × X) Unit ℂ) : Matrix (X × X) (X × X) ℂ :=
  Matrix.of fun p q => c (q.1, p.1) () * c (p.2, q.2) ()

/-- **Closing a matrix on two legs by a unitary cup on each side is its trace**: `Tr (Wᴴ E W) = Tr E` for
`W = Dᵀ ⊗ D`. -/
theorem unitary_pairClosure_trace (D : Matrix X X ℂ) (hu : D * Dᴴ = 1) (E : Matrix (X × X) (X × X) ℂ) :
    ((Dᵀ ⊗ₖ D)ᴴ * E * (Dᵀ ⊗ₖ D)).trace = E.trace := by
  have hu' : Dᴴ * D = 1 := mul_eq_one_comm.mp hu
  have hT : Dᵀ * (Dᵀ)ᴴ = 1 := by
    have e : (Dᵀ)ᴴ = (Dᴴ)ᵀ := by ext i j; simp
    rw [e, ← Matrix.transpose_mul, hu', Matrix.transpose_one]
  have hW : (Dᵀ ⊗ₖ D) * (Dᵀ ⊗ₖ D)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hT, hu, Matrix.one_kronecker_one]
  rw [Matrix.trace_mul_cycle, hW, Matrix.one_mul]

/-- **Closing a matrix on two legs by two cups of a standard special dagger Frobenius algebra is its trace**
(Lemma 15.17): with the cup `c = mᴴ η`, `Tr (Wᴴ E W) = Tr E` for the matrix `W` of the two cups side by side. -/
theorem frobeniusPairClosure_trace {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (unitNorm : (ηᴴ * η) () () = Fintype.card X)
    (E : Matrix (X × X) (X × X) ℂ) :
    ((pairCupMatrix (mᴴ * η))ᴴ * E * pairCupMatrix (mᴴ * η)).trace = E.trace := by
  set D := frobeniusCupMatrix m η
  have twice : D * D.map star = 1 :=
    frobeniusCupMatrix_mul_conjugate m η laws conjTranspose_one (Matrix.one_mul m)
      (by rw [one_kronecker_one, Matrix.mul_one]) (by rw [one_kronecker_one, Matrix.mul_one])
  have norm : (Dᴴ * D).trace = (1 : Matrix X X ℂ).trace := by
    rw [frobeniusCupMatrix_normSq m η laws.special (Matrix.one_mul η), unitNorm, trace_one]
  have symm := antilinearInvolution_matrix_symmetric D 1 conjTranspose_one twice norm
  have gram := antilinearInvolution_matrix_gram D 1 conjTranspose_one twice norm
  have reshape (i j : X) : (mᴴ * η) (i, j) () = D i j := by
    change D j i = D i j
    exact congrArg (fun M : Matrix X X ℂ => M j i) symm
  have hW : pairCupMatrix (mᴴ * η) = Dᵀ ⊗ₖ D := by
    ext p q
    simp only [pairCupMatrix, Matrix.of_apply, reshape, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hW]
  exact unitary_pairClosure_trace D gram E

end SymPlGH.Evaluation.Odd.Fine
