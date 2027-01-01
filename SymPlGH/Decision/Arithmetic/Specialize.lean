module

public import SymPlGH.Decision.Arithmetic.Bound
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The specialization from a unimodular change of coordinates

See Lemmas 18.4 and 17.29. Let `z₁, …, zₙ` be nonzero complex numbers, `U V` integer matrices
with `U V = 1` and `F` a set of coordinates such that every relation `v`
(`z^v = 1`) has `(V v)_F = 0`, and `g_k = z^{U e_k}` is of finite order for
`k ∉ F`. For numbers `r_k` (`k ∈ F`) whose only relation is the trivial one,
put `Bᵢ = ∏_{k ∉ F} g_k^{(V eᵢ)_k} · ∏_{k ∈ F} r_k^{(V eᵢ)_k}`. Then the
`Bᵢ` have exactly the relations of the `zᵢ` (`isRelC_spec_iff`): since
`x = ∑_k (V x)_k U e_k`, `z^v = ∏_k g_k^{(V v)_k}` and
`B^v = ∏_{k ∉ F} g_k^{(V v)_k} ∏_{k ∈ F} r_k^{(V v)_k}`, and a product of
a root of unity with a positive real number is one only if both are.
No elementary divisors are used.
-/

@[expose] public section

namespace SymPlGH.Decision.Arithmetic

open Matrix

variable {n : ℕ}

/-- `∏ zᵢ^{vᵢ}`. -/
noncomputable def pw (z : Fin n → ℂ) (v : Fin n → ℤ) : ℂ := ∏ i, z i ^ v i

/-- For nonzero `zᵢ`, the monomial map `v ↦ ∏ zᵢ ^ vᵢ` turns addition of integer exponent vectors
    into multiplication. -/
theorem pw_add (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (v w : Fin n → ℤ) :
    pw z (v + w) = pw z v * pw z w := prod_zpow_add v w hz

/-- The monomial with zero exponent vector is `1`. -/
theorem pw_zero (z : Fin n → ℂ) : pw z 0 = 1 := by simp [pw]

/-- The monomial of `c • v` is the `c`-th power of the monomial of `v`. -/
theorem pw_smul (z : Fin n → ℂ) (c : ℤ) (v : Fin n → ℤ) : pw z (c • v) = pw z v ^ c := by
  simp only [pw, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, _root_.zpow_mul]

/-- For nonzero `zᵢ`, the monomial of a sum of exponent vectors is the product of the monomials. -/
theorem pw_sum (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → ℤ) : pw z (∑ k ∈ s, f k) = ∏ k ∈ s, pw z (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pw_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, pw_add z hz, ih]

/-- Column `k` of a matrix. -/
def col (U : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : Fin n → ℤ := fun i => U i k

/-- If `U * V = 1` for integer matrices, every integer vector `x` is the combination of the columns
    of `U` with coefficients `V *ᵥ x`. -/
theorem decompose (U V : Matrix (Fin n) (Fin n) ℤ) (hUV : U * V = 1) (x : Fin n → ℤ) :
    x = ∑ k, (V *ᵥ x) k • col U k := by
  have h : U *ᵥ (V *ᵥ x) = x := by rw [mulVec_mulVec, hUV, one_mulVec]
  conv_lhs => rw [← h]
  ext i
  simp [mulVec, dotProduct, col, Finset.sum_apply, mul_comm]

/-- `z^x = ∏_k g_k^{(V x)_k}`. -/
theorem pw_decompose (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (U V : Matrix (Fin n) (Fin n) ℤ)
    (hUV : U * V = 1) (x : Fin n → ℤ) :
    pw z x = ∏ k, pw z (col U k) ^ (V *ᵥ x) k := by
  conv_lhs => rw [decompose U V hUV x]
  rw [pw_sum z hz]
  exact Finset.prod_congr rfl fun k _ => pw_smul z _ _

/-- A product of integer powers of a nonzero `a` is `a` to the sum of the exponents. -/
theorem prod_zpow_eq_zpow_sum {ι : Type*} (a : ℂ) (ha : a ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ ha]

/-- The specialized numbers. -/
noncomputable def specVal (z : Fin n → ℂ) (U V : Matrix (Fin n) (Fin n) ℤ) (F : Finset (Fin n))
    (r : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∏ k, (if k ∈ F then r k else pw z (col U k)) ^ V k i

/-- The monomial of the specialized values at an exponent vector `v` is the product over the
    columns of `U` of the specialized generators raised to the coordinates of `V *ᵥ v`. -/
theorem pw_specVal (z : Fin n → ℂ) (U V : Matrix (Fin n) (Fin n) ℤ) (F : Finset (Fin n))
    (r : Fin n → ℂ) (hg : ∀ k, (if k ∈ F then r k else pw z (col U k)) ≠ 0) (v : Fin n → ℤ) :
    pw (specVal z U V F r) v = ∏ k, (if k ∈ F then r k else pw z (col U k)) ^ (V *ᵥ v) k := by
  set g : Fin n → ℂ := fun k => if k ∈ F then r k else pw z (col U k)
  show ∏ i, (∏ k, g k ^ V k i) ^ v i = ∏ k, g k ^ (V *ᵥ v) k
  calc ∏ i, (∏ k, g k ^ V k i) ^ v i = ∏ i, ∏ k, g k ^ (V k i * v i) :=
        Finset.prod_congr rfl fun i _ => by
          rw [← Finset.prod_zpow]
          exact Finset.prod_congr rfl fun k _ => by rw [_root_.zpow_mul]
    _ = ∏ k, ∏ i, g k ^ (V k i * v i) := Finset.prod_comm
    _ = ∏ k, g k ^ (V *ᵥ v) k := Finset.prod_congr rfl fun k _ => by
          rw [prod_zpow_eq_zpow_sum _ (hg k)]
          rfl

end SymPlGH.Decision.Arithmetic
