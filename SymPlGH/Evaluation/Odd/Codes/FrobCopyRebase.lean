module

public import SymPlGH.Evaluation.Frames.CopyBasis
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeCompress
public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints
public import SymPlGH.Statement.QbarConjugation

@[expose] public section

attribute [local simp] Function.swap

/-!
# A commutative code is a COPY code in an algebraic orthonormal basis (Theorem 13.16 and Lemmas 13.19, 15.17 and 15.23)

Section 13 (a nonzero special dagger Frobenius algebra can be used as a code, provided the
commutativity condition holds; a named point is a norm-one copied state with counit one), Lemma 13.19 (opened
points: a COPY code is read in the basis of its points), Lemma 15.23 (the entries of the datum lie in a
number field).

The copyable orthonormal idempotents of a commutative special dagger Frobenius algebra (`Frames.exists_copyBasis`) are
the matrix units of width one of its coefficient algebra. When the projection, the product and the unit have algebraic
entries, the coefficient algebra may be split over `Qbar`, so the copyable idempotents have algebraic entries
(`exists_algebraic_copyBasis`). For a code with projection `1` they form a unitary `U` of the code space with algebraic
entries in which the code is a COPY code: `Uᴴ m (U ⊗ U)` is COPY and `Uᴴ η` is the all-ones column
(`FrobCode.exists_copyRebase`). A code compressed to coordinates of its range is commutative when the code is
(`FrobCode.compress_comm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **A code compressed to coordinates of its range is commutative when the code is**: `vᴴ m (v ⊗ v)` is symmetric in
its two inputs. -/
theorem FrobCode.compress_comm (K : FrobCode) {k : ℕ} (v : Matrix K.H (Fin k) ℂ) (iso : vᴴ * v = 1)
    (range : v * vᴴ = K.P) (comm : ∀ x y z, K.m x (y, z) = K.m x (z, y)) :
    ∀ x y z, (K.compress v iso range).m x (y, z) = (K.compress v iso range).m x (z, y) := by
  have h : ∀ x y z : Fin k, (vᴴ * K.m * (v ⊗ₖ v)) x (y, z) = (vᴴ * K.m * (v ⊗ₖ v)) x (z, y) := by
    intro x y z
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_comm (v i z)]
      refine congrArg (· * _) ?_
      exact Finset.sum_congr rfl fun a _ => by rw [comm]
  exact h

end SymPlGH.Evaluation.Odd.Codes
