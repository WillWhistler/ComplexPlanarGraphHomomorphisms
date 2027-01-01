module

public import SymPlGH.Paper.Section15NumberingCup

/-!
# The trace of a left multiplication in a special dagger Frobenius algebra of matrices

For a special dagger Frobenius algebra `(N, m, η)` of matrices, with the coordinate flip `τ` of `N × N`:

* `adjoint_mul_apply`: the coproduct of a coordinate vector is its product with the cup on the first leg,
  `mᴴ e_j = (m ⊗ 1)(e_j ⊗ mᴴ η)`;
* `trace_leftAction_eq`: **the trace of a left multiplication is the pairing with `m τ mᴴ η`**,
  `tr L_a = (m τ mᴴ η)ᴴ a`;
* `std_iff`: hence the standard form `ηᴴ a = tr L_a` holds for all `a` exactly when `m τ (mᴴ η) = η`, that is when
  the algebra is symmetric for the plain flip;
* `unitNorm_of_std`: in the standard form the squared norm of the unit is the dimension.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition
open scoped Kronecker ComplexOrder

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The coordinate flip of `N × N`. -/
def coordFlip (N : Type) [DecidableEq N] : Matrix (N × N) (N × N) ℂ :=
  Matrix.of fun p q => if p = q.swap then 1 else 0

variable {m : Matrix N (N × N) ℂ} {η : Matrix N Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix m η 1)
include laws

theorem unit_right_apply (r x : N) : ∑ t, m r (x, t) * η t () = if r = x then 1 else 0 := by
  have h := congrFun (congrFun laws.rightUnit r) x
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single x fun i hi => Finset.sum_eq_zero fun k _ => by
      simp [insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hi]] at h
  rw [← Matrix.one_apply, ← h]
  simp [insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **The coproduct of a coordinate vector** is its product with the cup on the first leg. -/
theorem adjoint_mul_apply (j p q : N) : star (m j (p, q)) = ∑ s, m p (j, s) * algCup m η (s, q) () := by
  have e : ∀ s, algCup m η (s, q) () = ∑ t, star (m t (s, q)) * η t () := fun s => by
    simp [algCup, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [e, Finset.mul_sum]
  have h1 : ∀ t, ∑ s, m p (j, s) * (star (m t (s, q)) * η t ()) =
      (∑ r, star (m r (p, q)) * m r (j, t)) * η t () := fun t => by
    rw [frobenius_apply laws p q j t, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm]
  simp only [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ r, ∑ t, star (m r (p, q)) * m r (j, t) * η t () = star (m r (p, q)) * if r = j then 1 else 0 :=
    fun r => by
      rw [← unit_right_apply laws r j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The trace of a left multiplication** is the pairing with `m τ mᴴ η`. -/
theorem trace_leftAction_eq (a : Matrix N Unit ℂ) :
    (frobeniusLeftAction m a).trace = ((m * coordFlip N * (mᴴ * η))ᴴ * a) () () := by
  have hw : ∀ p, star ((m * coordFlip N * (mᴴ * η)) p ()) = ∑ k, m k (p, k) := fun p => by
    have e : (m * coordFlip N * (mᴴ * η)) p () = ∑ k, ∑ s, m p (k, s) * algCup m η (s, k) () := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [Matrix.mul_apply, Fintype.sum_eq_single (s, k) fun q hq => by
        simp only [coordFlip, Matrix.of_apply]
        rw [if_neg (fun h => hq (by rw [← Prod.swap_swap q, ← h]; rfl)), zero_mul]]
      simp [coordFlip, algCup]
    rw [e, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← adjoint_mul_apply laws k p k, star_star]
  rw [Matrix.trace, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hw, leftAction_apply, Finset.sum_mul, Matrix.diag]
  rw [Finset.sum_comm]

/-- **The standard form holds exactly when the algebra is symmetric for the plain flip**. -/
theorem std_iff :
    (∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace) ↔ m * coordFlip N * (mᴴ * η) = η := by
  constructor
  · intro h
    have hv : ∀ a : Matrix N Unit ℂ, ((η - m * coordFlip N * (mᴴ * η))ᴴ * a) () () = 0 := fun a => by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_apply, h a, trace_leftAction_eq laws, sub_self]
    have h0 := hv (η - m * coordFlip N * (mᴴ * η))
    have hz : η - m * coordFlip N * (mᴴ * η) = 0 := by
      rw [← Matrix.conjTranspose_mul_self_eq_zero]
      ext u v
      obtain rfl : u = () := rfl
      obtain rfl : v = () := rfl
      exact h0
    exact (sub_eq_zero.mp hz).symm
  · intro h a
    rw [trace_leftAction_eq laws, h]

/-- In the standard form the squared norm of the unit is the dimension. -/
theorem unitNorm_of_std (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace) :
    (ηᴴ * η) () () = Fintype.card N := by
  rw [std, show frobeniusLeftAction m η = 1 from laws.leftUnit, Matrix.trace_one]

end SymPlGH.Paper.Section15
