module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductGradeWordSplitValue
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# A parallel-edge equality connector from a torsion Hadamard block

One edge at the first port and `order - 1` parallel edges at the
second port meet at a new opposite-shore vertex. Summing its colour
forms the row Gram matrix. For root-of-unity entries, positive powers
replace inverses, so inverse row orthogonality makes this a scaled
equality connector. The midpoint has degree `order`; the two port
degrees are `1` and `order - 1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

/-- Value of the physical parallel-edge path after summing the
opposite-shore midpoint colour. -/
def parallelPathConnector {L R K : Type*}
    [Fintype R] [Field K]
    (block : L → R → K) (order : ℕ) (x y : L) : K :=
  ∑ z : R, block x z * block y z ^ (order - 1)

/-- A root-of-unity entry's inverse is a positive power. -/
theorem rootPower_pred_eq_inv {K : Type*} [Field K]
    (a : K) (order : ℕ) (hpositive : 0 < order)
    (hroot : a ^ order = 1) :
    a ^ (order - 1) = a⁻¹ := by
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (Nat.ne_of_gt hpositive)] at hroot
    exact zero_ne_one hroot
  have hmul : a ^ (order - 1) * a = 1 := by
    rw [← pow_succ, show order - 1 + 1 = order by omega]
    exact hroot
  calc
    a ^ (order - 1) = a ^ (order - 1) * (a * a⁻¹) := by
      simp [ha]
    _ = (a ^ (order - 1) * a) * a⁻¹ := by ring
    _ = a⁻¹ := by rw [hmul, one_mul]

/-- Inverse row orthogonality turns the physical midpoint sum into
the scaled equality factor used by vertex-path contraction. -/
theorem parallelPathConnector_eq_scaledEquality
    {L R K : Type*} [Fintype R] [DecidableEq L] [Field K]
    (block : L → R → K) (order : ℕ)
    (hpositive : 0 < order)
    (hroot : ∀ x z, block x z ^ order = 1)
    (scalar : K)
    (horth : ∀ x y,
      (∑ z : R, block x z * (block y z)⁻¹) =
        scaledEqualityConnector scalar x y)
    (x y : L) :
    parallelPathConnector block order x y =
      scaledEqualityConnector scalar x y := by
  unfold parallelPathConnector
  simp_rw [rootPower_pred_eq_inv (block y _) order hpositive
    (hroot y _)]
  exact horth x y

/-- Mathlib's complex Hadamard predicate supplies the inverse row
orthogonality needed by the physical connector. -/
theorem hadamard_inverse_row_orthogonality
    {C : Type*} [Fintype C] [DecidableEq C]
    (block : C → C → ℂ)
    (hHadamard : Matrix.IsHadamard
      (fun i j : C => block i j))
    (x y : C) :
    (∑ z : C, block x z * (block y z)⁻¹) =
      scaledEqualityConnector (Fintype.card C : ℂ) x y := by
  have hstar (z : C) :
      star (block y z) = (block y z)⁻¹ :=
    eq_inv_of_mul_eq_one_right
      (Unitary.mul_star_self_of_mem (hHadamard.apply_mem y z))
  have hrow := congrArg
    (fun M : Matrix C C ℂ => M x y) hHadamard.mul_conjTranspose
  change (∑ z : C, block x z * star (block y z)) =
    (Fintype.card C : ℂ) * (if x = y then 1 else 0) at hrow
  simp_rw [hstar] at hrow
  simpa [scaledEqualityConnector] using hrow

end SymPlGH.TwoSorted
