module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherProjectiveColors
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

attribute [local simp] Function.swap

/-!
# Recursive starter signatures for the specified-degree hardness proof

The circular construction in Kowalczyk's Lemma 51 has transfer
`M = A * B` with symmetric `A` and `B`. Its `M^k * A` signatures
remain symmetric. When no positive power of `M` is a scalar matrix,
the three-coordinate signatures for distinct powers are independent.
-/

namespace SymPlGH.Bridge

open scoped Matrix

noncomputable section

variable {K : Type*} [Field K]

private theorem starter_pow_intertwine (A B : Matrix (Fin 2) (Fin 2) K) (k : ℕ) :
    A * (B * A) ^ k = (A * B) ^ k * A := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc A, ih]
      simp only [mul_assoc]

/-- The recursive starter of two symmetric matrices is symmetric. -/
theorem guoWilliams_recursiveStarter_isSymm (A B : Matrix (Fin 2) (Fin 2) K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (k : ℕ) :
    ((A * B) ^ k * A).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_mul, symmetricA, symmetricB]
  exact starter_pow_intertwine A B k

/-- Nonsingular powers of the transition produce distinct projective
starters provided no positive power is scalar. -/
theorem guoWilliams_recursiveStarter_not_proportional
    (M A : Matrix (Fin 2) (Fin 2) K) (transitionUnit : IsUnit M) (starterUnit : IsUnit A)
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : K, M ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) K))
    {first second : ℕ} (distinct : first ≠ second) (c : K) :
    M ^ first * A ≠ c • (M ^ second * A) := by
  have lower (i j : ℕ) (ordered : j < i) (scalar : K) :
      M ^ i * A ≠ scalar • (M ^ j * A) := by
    intro equal
    have power_eq : M ^ i = scalar • M ^ j := starterUnit.mul_right_cancel (by
      simpa only [Matrix.smul_mul] using equal)
    have combine : M ^ j * M ^ (i - j) = M ^ j * (scalar • (1 : Matrix (Fin 2) (Fin 2) K)) := by
      rw [← pow_add, show j + (i - j) = i by omega, Matrix.mul_smul, mul_one]
      exact power_eq
    exact nonScalar (i - j) (by omega) scalar ((transitionUnit.pow j).mul_left_cancel combine)
  rcases lt_or_gt_of_ne distinct with ordered | ordered
  · intro equal
    have nonzero : c ≠ 0 := by
      intro zero
      rw [zero, zero_smul] at equal
      exact ((transitionUnit.pow first).mul starterUnit).ne_zero equal
    apply lower second first ordered c⁻¹
    have reverse := congrArg (c⁻¹ • ·) equal
    rw [smul_smul, inv_mul_cancel₀ nonzero, one_smul] at reverse
    exact reverse.symm
  · exact lower first second ordered c

/-- The `00,01,11` coordinates of the symmetric starter after the
specified number of recursive applications. -/
def guoWilliamsRecursiveStarterCoordinates (A B : Matrix (Fin 2) (Fin 2) K) (k : ℕ) : Fin 3 → K :=
  let M := (A * B) ^ k * A
  ![M 0 0, M 0 1, M 1 1]

omit [Field K] in
private theorem symmetricCoordinates_ext (M N : Matrix (Fin 2) (Fin 2) K)
    (symmetricM : M.IsSymm) (symmetricN : N.IsSymm)
    (equal : (![M 0 0, M 0 1, M 1 1] : Fin 3 → K) = ![N 0 0, N 0 1, N 1 1]) :
    M = N := by
  have entry₀ := congrFun equal 0
  have entry₁ := congrFun equal 1
  have entry₂ := congrFun equal 2
  change M 0 0 = N 0 0 at entry₀
  change M 0 1 = N 0 1 at entry₁
  change M 1 1 = N 1 1 at entry₂
  have entry₁' : M 1 0 = N 1 0 := (symmetricM.apply 0 1).trans (entry₁.trans (symmetricN.apply 0 1).symm)
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- The independently computed symmetric starter vectors can be fed
directly to the three-finisher projective selection theorem. -/
theorem guoWilliams_recursiveStarter_cross_ne
    (A B : Matrix (Fin 2) (Fin 2) K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (starterUnit : IsUnit A)
    (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : K, (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) K))
    {first second : ℕ} (distinct : first ≠ second) :
    guoWilliamsRecursiveStarterCoordinates A B first ⨯₃
      guoWilliamsRecursiveStarterCoordinates A B second ≠ 0 := by
  let M := (A * B) ^ first * A
  let N := (A * B) ^ second * A
  let v := guoWilliamsRecursiveStarterCoordinates A B first
  let w := guoWilliamsRecursiveStarterCoordinates A B second
  have symmetricM := guoWilliams_recursiveStarter_isSymm A B symmetricA symmetricB first
  have symmetricN := guoWilliams_recursiveStarter_isSymm A B symmetricA symmetricB second
  have v_ne : v ≠ 0 := by
    intro zero
    have matrix_zero : M = 0 := symmetricCoordinates_ext M 0 symmetricM (by simp) (by
      funext port
      fin_cases port <;> exact congrFun zero _)
    exact ((transitionUnit.pow first).mul starterUnit).ne_zero matrix_zero
  change v ⨯₃ w ≠ 0
  rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff' v_ne]
  intro c equal
  have symmetricScaled : (c • M).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_smul, symmetricM]
  have matched : N = c • M := symmetricCoordinates_ext N (c • M) symmetricN symmetricScaled (by
    funext port
    fin_cases port <;> exact congrFun equal.symm _)
  exact guoWilliams_recursiveStarter_not_proportional (A * B) A transitionUnit starterUnit nonScalar
    distinct.symm c matched

end

end SymPlGH.Bridge
