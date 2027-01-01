module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeHadamardCap

/-!
# The compensated checkerboard cap in the cyclic palette

The path of one edge and its complementary bundle gives the
normalized row orthogonality sum. The unused left vertex in
the signed path contributes one further full colour count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {q : ℕ} {H P : Presentation q q}
    (period : ℕ) (positive : 0 < period)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))

include positive block torsion hadamard in
/-- The original row orthogonality moves through the exact field
embedding. Every path has precisely `period` source edges. -/
theorem cyclicParallelPath_eq_scaledEquality (x y : Fin q) :
    parallelPathConnector P.block period x y =
      scaledEqualityConnector ((q : P.field.K) * edgeScalar ^ period) x y := by
  have ortho (a b : Fin q) :
      (∑ z : Fin q, H.block a z * (H.block b z)⁻¹) = scaledEqualityConnector (q : H.field.K) a b := by
    simpa only [Fintype.card_fin] using
      exact_inverse_row_orthogonality_of_hadamard H.block H.field.complexEmbedding hadamard a b
  have powers : edgeScalar * edgeScalar ^ (period-1) = edgeScalar ^ period := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel positive]
  calc
    _ = edgeScalar ^ period * embed (parallelPathConnector H.block period x y) := by
      unfold parallelPathConnector
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [block x z, block y z, mul_pow, map_mul, map_pow, ← powers]
      ring
    _ = _ := by
      rw [parallelPathConnector_eq_scaledEquality H.block period positive torsion (q : H.field.K) ortho x y]
      by_cases same : x = y <;> simp [scaledEqualityConnector, same, mul_comm]

end SymPlGH.TwoSorted

namespace SymPlGH.Record

open SymPlGH.TwoSorted
open scoped Classical

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))

/-- The colour sum at the isolated vertex and orthogonality at
the path midpoint each contribute a factor `q`. -/
def checkerboardCyclicFaceCapScale : P.field.K :=
  (q : P.field.K)^2 * edgeScalar ^ period

/-- The cyclic face cap scale is nonzero for an inhabited palette with nonzero edge scalar. -/
theorem checkerboardCyclicFaceCapScale_ne_zero (inhabited : 0 < q) (live : edgeScalar ≠ 0) :
    checkerboardCyclicFaceCapScale (P := P) period edgeScalar ≠ 0 := by
  let _ : CharZero P.field.K := Algebra.charZero_of_charZero ℚ P.field.K
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr inhabited.ne')) (pow_ne_zero _ live)

end SymPlGH.Record
