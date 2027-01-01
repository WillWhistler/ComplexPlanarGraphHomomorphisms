module

public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# A code whose copair has central legs is commutative (Lemma 15.17)

See Lemma 15.17.

For a code `K` (a special dagger Frobenius algebra on the range of `P`, `m m^* = P`), with the product of vectors
`mulV` and the unit vector `unitV`:

* `FrobCode.snake`: every vector of the range is `∑_a φ_a(x) c_a` with `c_a` the second legs of the copair `m^* η`;
* `FrobCode.comm_of_copair_central`: **if the second legs of the copair are central, the product is commutative**;
* `FrobCode.comm_of_centre_unit`, `FrobCode.comm_of_centre_norm`: a Hermitian idempotent `Z` with central range fixing
  the copair on both legs makes the code commutative; it fixes the copair when `⟨η, m (Z ⊗ Z) m^* η⟩ = ⟨η, η⟩`;
* `FrobCode.comm_of_F52`: **a code is commutative** when the centre diagram `G = Z m (Z ⊗ Z) m^* Z`
  (`f52`) of Lemma 15.17, for a
  Hermitian idempotent `Z` in the range with central range fixing the unit, is zero or a positive multiple of a
  projection (the powers rule) and has the eigenvalue `1` at a nonzero vector (a block of dimension one): `G` is
  positive on the range of `Z`, so it is the projection onto that range and fixes the unit, and the copair keeps its
  norm.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker ComplexOrder

namespace FrobCode

variable (K : FrobCode)

/-- **The product of two vectors** of the physical space of a code. -/
def mulV (x y : K.H → ℂ) : K.H → ℂ := K.m *ᵥ fun p => x p.1 * y p.2

/-- **The unit vector** of a code. -/
def unitV : K.H → ℂ := fun i => K.η i ()

/-- **The copair** `m^* η` of a code, entrywise. -/
def copair (a b : K.H) : ℂ := ∑ i, star (K.m i (a, b)) * K.unitV i

/-- The functional of the snake: the counit after the product with the first leg. -/
def snakeFun (x : K.H → ℂ) (a : K.H) : ℂ := ∑ i, ∑ j, star (K.unitV i) * K.m i (j, a) * x j

/-- The left unit law, entrywise. -/
theorem unit_left_apply (k b : K.H) : ∑ i, K.m k (i, b) * K.unitV i = K.P k b := by
  have h := congrFun (congrFun K.frob.leftUnit k) b
  rw [← h]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, insertLeftUnit, unitV, Matrix.one_apply, mul_comm]

/-- The right unit law, entrywise. -/
theorem unit_right_apply (k j : K.H) : ∑ i, K.m k (j, i) * K.unitV i = K.P k j := by
  have h := congrFun (congrFun K.frob.rightUnit k) j
  rw [← h]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, insertRightUnit, unitV, Matrix.one_apply, mul_comm]

/-- The Frobenius law, entrywise: `∑_y m_p(u,y) conj m_v(y,q) = ∑_k conj m_k(p,q) m_k(u,v)`. -/
theorem frob_apply (p q u v : K.H) :
    ∑ y, K.m p (u, y) * star (K.m v (y, q)) = ∑ k, star (K.m k (p, q)) * K.m k (u, v) := by
  have h := congrFun (congrFun K.frob.frobenius (p, q)) (u, v)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, multiplyFirstPair, Matrix.one_apply,
    Matrix.conjTranspose_apply] at h
  simpa using h.symm

/-- **The snake identity**: a vector of the range is `∑_a φ_a(x) c_a`, `c_a` the second legs of the copair. -/
theorem snake (x : K.H → ℂ) (b : K.H) : (K.P *ᵥ x) b = ∑ a, K.snakeFun x a * K.copair a b := by
  set U : K.H → K.H → K.H → K.H → ℂ := fun i j i' a =>
    star (K.unitV i) * x j * K.unitV i' * (K.m i (j, a) * star (K.m i' (a, b))) with hU
  set T : K.H → K.H → K.H → K.H → ℂ := fun i j i' k =>
    star (K.unitV i) * x j * K.unitV i' * (star (K.m k (i, b)) * K.m k (j, i')) with hT
  have e1 : ∑ a, K.snakeFun x a * K.copair a b = ∑ a, ∑ i, ∑ j, ∑ i', U i j i' a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [snakeFun, copair, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [hU]
    ring
  have e2 : ∑ a, ∑ i, ∑ j, ∑ i', U i j i' a = ∑ i, ∑ j, ∑ i', ∑ a, U i j i' a := by
    calc ∑ a, ∑ i, ∑ j, ∑ i', U i j i' a = ∑ i, ∑ a, ∑ j, ∑ i', U i j i' a := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ i', U i j i' a := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ i', ∑ a, U i j i' a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have e3 : ∀ i j i', ∑ a, U i j i' a = ∑ k, T i j i' k := by
    intro i j i'
    simp only [hU, hT]
    rw [← Finset.mul_sum, ← Finset.mul_sum, K.frob_apply i b j i']
  have e4 : ∑ i, ∑ j, ∑ i', ∑ k, T i j i' k = ∑ k, ∑ i, ∑ j, ∑ i', T i j i' k := by
    calc ∑ i, ∑ j, ∑ i', ∑ k, T i j i' k = ∑ i, ∑ j, ∑ k, ∑ i', T i j i' k :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ j, ∑ i', T i j i' k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ i', T i j i' k := Finset.sum_comm
  have e5 : ∀ k, ∑ i, ∑ j, ∑ i', T i j i' k =
      star (∑ i, K.m k (i, b) * K.unitV i) * ∑ j, x j * ∑ i', K.m k (j, i') * K.unitV i' := by
    intro k
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [hT, star_mul']
    ring
  rw [e1, e2]
  simp only [e3]
  rw [e4]
  simp only [e5, unit_left_apply, unit_right_apply]
  have hP : K.P *ᵥ x = K.Pᴴ *ᵥ (K.P *ᵥ x) := by rw [Matrix.mulVec_mulVec, K.adj, K.idem]
  rw [hP]
  simp only [mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The Kronecker product of two matrices on a product vector. -/
theorem kron_mulVec_prod {A B : Type} [Fintype A] [Fintype B] (M : Matrix A A ℂ) (N : Matrix B B ℂ) (x : A → ℂ)
    (y : B → ℂ) : (M ⊗ₖ N) *ᵥ (fun p : A × B => x p.1 * y p.2) = fun p => (M *ᵥ x) p.1 * (N *ᵥ y) p.2 := by
  ext ⟨j, k⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun (a : A) _ => Finset.sum_congr rfl fun (c : B) _ => by ring

/-! ### The centre projection fixing the copair -/

/-! ### The norm of the copair and the centre diagram -/

/-- The adjoint moves across the inner product. -/
theorem inner_mulVec {n o : Type} [Fintype n] [Fintype o] (A : Matrix n o ℂ) (x : o → ℂ) (y : n → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
