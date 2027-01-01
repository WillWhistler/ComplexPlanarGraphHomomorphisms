module

public import SymPlGH.Core.Native.NativeBankTraceForward

/-!
# Trace the bent first reader in occupied coordinates

The same pairing recovers the first map by the snake identity.
An actual nonzero state therefore stays nonzero through the bend.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open scoped Matrix Kronecker

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
  (J : Matrix X A ℂ) (S : Matrix A A ℂ)

/-- The filled column uses the occupied trace cup, after the
first reader and the unmodified dual identity. -/
def bentTraceColumn : Matrix (X × A) Unit ℂ := (J ⊗ₖ (1 : Matrix A A ℂ)) * (pairingRow S)ᴴ

omit [Fintype X] in
/-- Read the first and second retained coordinates of the bend. -/
theorem bentTraceColumn_apply (x : X) (a : A) :
    bentTraceColumn J S (x,a) () = (J * S.map (starRingEnd ℂ)) x a := by
  simp only [bentTraceColumn, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, pairingRow, Matrix.map_apply, starRingEnd_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype X] in
/-- Sewing that same column against the swapped trace restores
the original first reader on every coordinate of its input. -/
theorem bentTraceColumn_snake (unitary : S * Sᴴ = 1) :
    (Matrix.of (fun x a => bentTraceColumn J S (x,a) ()) * Sᵀ) = J := by
  have entries : (Matrix.of fun x a => bentTraceColumn J S (x,a) ()) = J * S.map (starRingEnd ℂ) :=
    Matrix.ext (bentTraceColumn_apply J S)
  have transpose : Sᴴ.map (starRingEnd ℂ) = Sᵀ := by
    ext a b
    simp only [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, starRingEnd_apply, star_star]
  have normalized := congrArg (fun T : Matrix A A ℂ => T.map (starRingEnd ℂ)) unitary
  rw [Matrix.map_mul, transpose, Matrix.map_one _ (map_zero _) (map_one _)] at normalized
  rw [entries, Matrix.mul_assoc, normalized, Matrix.mul_one]

omit [Fintype X] in
/-- A first reader with nonzero output on its vacuum gives a
nonzero filled state for the second reader. -/
theorem bentTraceColumn_nonzero (unitary : S * Sᴴ = 1) {v : A → ℂ} (live : J *ᵥ v ≠ 0) :
    (bentTraceColumn J S).col () ≠ 0 := by
  intro zero
  have entries : (Matrix.of fun x a => bentTraceColumn J S (x,a) ()) = 0 := by
    ext x a
    exact congrFun zero (x,a)
  have restored := bentTraceColumn_snake J S unitary
  rw [entries, Matrix.zero_mul] at restored
  exact live (by rw [← restored, Matrix.zero_mulVec])

end SymPlGH.NativeOwner
