module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFinisherPigeonhole
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Rank-two finisher separation

Each finisher maps three symmetric binary coordinates to two diagonal
coordinates. The cross product of its two rows is a kernel normal.
If the three normals form an invertible matrix, any two independent
starter signatures remain independent after at least one finisher.
This is the linear-algebra step of Kowalczyk's Lemma 49; the finite
colour bound is proved separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {K : Type*} [Field K]

/-- The three row-cross-product normals of the finisher family. -/
noncomputable def guoWilliamsFinisherNormalMatrix
    (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K :=
  fun i j => ((finisher i 0) ⨯₃ (finisher i 1)) j

/-- At least one finisher preserves independence of two starter
vectors when the three kernel normals are linearly independent. -/
theorem guoWilliamsFinisher_separates_pair
    (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) K)
    (m n : Fin 3 → K)
    (hnormal : (guoWilliamsFinisherNormalMatrix finisher).det ≠ 0)
    (hpair : m ⨯₃ n ≠ 0) :
    ∃ i : Fin 3,
      ((finisher i) *ᵥ m) 0 * ((finisher i) *ᵥ n) 1 -
        ((finisher i) *ᵥ m) 1 * ((finisher i) *ᵥ n) 0 ≠ 0 := by
  by_contra hnone
  push Not at hnone
  let normal := guoWilliamsFinisherNormalMatrix finisher
  have hzero : normal *ᵥ (m ⨯₃ n) = 0 := by
    funext i
    have hdot := cross_dot_cross
      (finisher i 0) (finisher i 1) m n
    change ((finisher i 0) ⨯₃ (finisher i 1)) ⬝ᵥ (m ⨯₃ n) =
      (finisher i 0 ⬝ᵥ m) * (finisher i 1 ⬝ᵥ n) -
        (finisher i 0 ⬝ᵥ n) * (finisher i 1 ⬝ᵥ m) at hdot
    have hproj :
        (finisher i 0 ⬝ᵥ m) * (finisher i 1 ⬝ᵥ n) -
          (finisher i 1 ⬝ᵥ m) * (finisher i 0 ⬝ᵥ n) = 0 := by
      simpa only [Matrix.mulVec, dotProduct] using hnone i
    change ((finisher i 0) ⨯₃ (finisher i 1)) ⬝ᵥ (m ⨯₃ n) = 0
    rw [hdot]
    simpa only [mul_comm] using hproj
  have hunit : IsUnit normal.det :=
    isUnit_iff_ne_zero.mpr hnormal
  have hinv := congrArg (fun v : Fin 3 → K => normal⁻¹ *ᵥ v) hzero
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul normal hunit,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact hpair hinv

end SymPlGH.Bridge
