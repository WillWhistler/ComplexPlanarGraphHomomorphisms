module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Finite-dimensional `*`-superalgebras in coordinates

Section 15 and Theorem 13.32: the letter algebras of the odd
record are finite-dimensional complex `*`-superalgebras with a positive faithful trace, read in
coordinates of the super fibre functor.

A `FinSuperStarAlgebra` is `ℂ^N` with a parity `γ` (a self-adjoint involution), a product
`m : Matrix (Fin N) (Fin N × Fin N) ℂ` (`x y = m (x ⊗ y)`), a unit `u` and a star
`x* = st (conj x)`, such that the product is associative, unital and even, the star is an even
anti-multiplicative involution, `τ z = ⟨u, z⟩` is a trace, and the coordinates are orthonormal
for the trace form: `τ(x* y) = ⟨x, y⟩`.

* `vecTensor`, `FinSuperStarAlgebra`, `mul`, `sstar`, `τ`, `inner`;
* bilinearity of the product, antilinearity of the star;
* `inner_mul_left`, `inner_mul_right`: left and right multiplications have adjoints `x*`;
* `inner_sstar`: the star is antiunitary; `γ_inner`: `γ` is self-adjoint;
* `γ_u`: the unit is even.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators

/-- The tensor product of two coordinate vectors. -/
def vecTensor {m n : Type} (x : m → ℂ) (y : n → ℂ) : m × n → ℂ := fun ij => x ij.1 * y ij.2

/-- The tensor product of vectors is additive in the left factor. -/
theorem vecTensor_add_left {m n : Type} (x x' : m → ℂ) (y : n → ℂ) :
    vecTensor (x + x') y = vecTensor x y + vecTensor x' y := by
  funext ij; simp [vecTensor, add_mul]

/-- The tensor product of vectors is additive in the right factor. -/
theorem vecTensor_add_right {m n : Type} (x : m → ℂ) (y y' : n → ℂ) :
    vecTensor x (y + y') = vecTensor x y + vecTensor x y' := by
  funext ij; simp [vecTensor, mul_add]

/-- The tensor product of vectors is linear in the left factor for scalar multiplication. -/
theorem vecTensor_smul_left {m n : Type} (c : ℂ) (x : m → ℂ) (y : n → ℂ) :
    vecTensor (c • x) y = c • vecTensor x y := by
  funext ij; simp [vecTensor, mul_assoc]

/-- The tensor product of vectors is linear in the right factor for scalar multiplication. -/
theorem vecTensor_smul_right {m n : Type} (c : ℂ) (x : m → ℂ) (y : n → ℂ) :
    vecTensor x (c • y) = c • vecTensor x y := by
  funext ij; simp [vecTensor]; ring

/-- A finite-dimensional complex `*`-superalgebra in orthonormal coordinates for its trace form. -/
structure FinSuperStarAlgebra where
  N : ℕ
  /-- The parity. -/
  γ : Matrix (Fin N) (Fin N) ℂ
  /-- The product `x y = m (x ⊗ y)`. -/
  m : Matrix (Fin N) (Fin N × Fin N) ℂ
  /-- The unit. -/
  u : Fin N → ℂ
  /-- The star `x* = st (conj x)`. -/
  st : Matrix (Fin N) (Fin N) ℂ
  γ_invol : γ * γ = 1
  γ_herm : γᴴ = γ
  assoc : ∀ x y z, m *ᵥ vecTensor (m *ᵥ vecTensor x y) z = m *ᵥ vecTensor x (m *ᵥ vecTensor y z)
  unit_left : ∀ x, m *ᵥ vecTensor u x = x
  unit_right : ∀ x, m *ᵥ vecTensor x u = x
  even : ∀ x y, γ *ᵥ (m *ᵥ vecTensor x y) = m *ᵥ vecTensor (γ *ᵥ x) (γ *ᵥ y)
  star_mul : ∀ x y, st *ᵥ star (m *ᵥ vecTensor x y) =
    m *ᵥ vecTensor (st *ᵥ star y) (st *ᵥ star x)
  star_star : ∀ x, st *ᵥ star (st *ᵥ star x) = x
  star_even : ∀ x, γ *ᵥ (st *ᵥ star x) = st *ᵥ star (γ *ᵥ x)
  /-- `τ z = ⟨u, z⟩` is a trace. -/
  trace : ∀ x y, star u ⬝ᵥ (m *ᵥ vecTensor x y) = star u ⬝ᵥ (m *ᵥ vecTensor y x)
  /-- The coordinates are orthonormal for the trace form. -/
  form : ∀ x y, star u ⬝ᵥ (m *ᵥ vecTensor (st *ᵥ star x) y) = star x ⬝ᵥ y

namespace FinSuperStarAlgebra

variable (A : FinSuperStarAlgebra)

/-- The product. -/
def mul (x y : Fin A.N → ℂ) : Fin A.N → ℂ := A.m *ᵥ vecTensor x y

/-- The star. -/
def sstar (x : Fin A.N → ℂ) : Fin A.N → ℂ := A.st *ᵥ star x

/-- The trace `τ z = ⟨u, z⟩`. -/
def τ (z : Fin A.N → ℂ) : ℂ := star A.u ⬝ᵥ z

/-- The inner product of the coordinates. -/
def inner {n : Type} [Fintype n] (x y : n → ℂ) : ℂ := star x ⬝ᵥ y

variable {A}

/-- The multiplication of a finite `*`-superalgebra is associative. -/
theorem mul_assoc' (x y z : Fin A.N → ℂ) : A.mul (A.mul x y) z = A.mul x (A.mul y z) := A.assoc x y z
/-- The unit is a left identity for the multiplication. -/
theorem one_mul' (x : Fin A.N → ℂ) : A.mul A.u x = x := A.unit_left x
/-- The unit is a right identity for the multiplication. -/
theorem mul_one' (x : Fin A.N → ℂ) : A.mul x A.u = x := A.unit_right x
/-- The grading operator is multiplicative. -/
theorem γ_mul (x y : Fin A.N → ℂ) : A.γ *ᵥ A.mul x y = A.mul (A.γ *ᵥ x) (A.γ *ᵥ y) := A.even x y
/-- The superstar reverses products: `(x y)^* = y^* x^*`. -/
theorem sstar_mul (x y : Fin A.N → ℂ) : A.sstar (A.mul x y) = A.mul (A.sstar y) (A.sstar x) :=
  A.star_mul x y
/-- The superstar is an involution. -/
theorem sstar_sstar (x : Fin A.N → ℂ) : A.sstar (A.sstar x) = x := A.star_star x
/-- The grading operator commutes with the super star. -/
theorem γ_sstar (x : Fin A.N → ℂ) : A.γ *ᵥ A.sstar x = A.sstar (A.γ *ᵥ x) := A.star_even x
/-- The trace is symmetric on products. -/
theorem τ_mul_comm (x y : Fin A.N → ℂ) : A.τ (A.mul x y) = A.τ (A.mul y x) := A.trace x y
/-- The trace of `x⋆ * y` is the inner product of `x` and `y`. -/
theorem τ_form (x y : Fin A.N → ℂ) : A.τ (A.mul (A.sstar x) y) = inner x y := A.form x y

/-- The grading operator is an involution. -/
theorem γ_γ (x : Fin A.N → ℂ) : A.γ *ᵥ (A.γ *ᵥ x) = x := by
  rw [mulVec_mulVec, A.γ_invol, one_mulVec]

/-! ### Bilinearity -/

/-- The multiplication distributes over addition on the right. -/
theorem mul_add (x y z : Fin A.N → ℂ) : A.mul x (y + z) = A.mul x y + A.mul x z := by
  simp [mul, vecTensor_add_right, mulVec_add]
/-- The multiplication distributes over addition on the left. -/
theorem add_mul (x y z : Fin A.N → ℂ) : A.mul (x + y) z = A.mul x z + A.mul y z := by
  simp [mul, vecTensor_add_left, mulVec_add]
/-- The multiplication is linear in the right factor for scalar multiplication. -/
theorem mul_smul (c : ℂ) (x y : Fin A.N → ℂ) : A.mul x (c • y) = c • A.mul x y := by
  simp [mul, vecTensor_smul_right, mulVec_smul]
/-- The multiplication is linear in the left factor for scalar multiplication. -/
theorem smul_mul (c : ℂ) (x y : Fin A.N → ℂ) : A.mul (c • x) y = c • A.mul x y := by
  simp [mul, vecTensor_smul_left, mulVec_smul]
/-- Multiplying by zero on the right gives zero. -/
theorem mul_zero (x : Fin A.N → ℂ) : A.mul x 0 = 0 := by
  have := A.mul_smul 0 x 0; simpa using this
/-- Multiplying by zero on the left gives zero. -/
theorem zero_mul (x : Fin A.N → ℂ) : A.mul 0 x = 0 := by
  have := A.smul_mul 0 0 x; simpa using this
/-- The multiplication distributes over subtraction on the right. -/
theorem mul_sub (x y z : Fin A.N → ℂ) : A.mul x (y - z) = A.mul x y - A.mul x z := by
  rw [eq_sub_iff_add_eq, ← mul_add, sub_add_cancel]
/-- The multiplication distributes over subtraction on the left. -/
theorem sub_mul (x y z : Fin A.N → ℂ) : A.mul (x - y) z = A.mul x z - A.mul y z := by
  rw [eq_sub_iff_add_eq, ← add_mul, sub_add_cancel]
/-- The multiplication commutes with negation of the right factor. -/
theorem mul_neg (x y : Fin A.N → ℂ) : A.mul x (-y) = -A.mul x y := by
  rw [eq_neg_iff_add_eq_zero, ← mul_add, neg_add_cancel, mul_zero]
/-- The multiplication commutes with negation of the left factor. -/
theorem neg_mul (x y : Fin A.N → ℂ) : A.mul (-x) y = -A.mul x y := by
  rw [eq_neg_iff_add_eq_zero, ← add_mul, neg_add_cancel, zero_mul]
/-- Multiplication on the left distributes over finite sums. -/
theorem mul_sum {κ : Type} (s : Finset κ) (x : Fin A.N → ℂ) (f : κ → Fin A.N → ℂ) :
    A.mul x (∑ k ∈ s, f k) = ∑ k ∈ s, A.mul x (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, mul_add, ih, Finset.sum_insert hk]
/-- Multiplication on the right distributes over finite sums. -/
theorem sum_mul {κ : Type} (s : Finset κ) (f : κ → Fin A.N → ℂ) (x : Fin A.N → ℂ) :
    A.mul (∑ k ∈ s, f k) x = ∑ k ∈ s, A.mul (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mul]
  | insert k s hk ih => rw [Finset.sum_insert hk, add_mul, ih, Finset.sum_insert hk]

/-- The superstar is additive. -/
theorem sstar_add (x y : Fin A.N → ℂ) : A.sstar (x + y) = A.sstar x + A.sstar y := by
  simp [sstar, star_add, mulVec_add]
/-- The superstar is conjugate linear. -/
theorem sstar_smul (c : ℂ) (x : Fin A.N → ℂ) : A.sstar (c • x) = star c • A.sstar x := by
  simp [sstar, star_smul, mulVec_smul]
/-- The superstar of zero is zero. -/
theorem sstar_zero : A.sstar 0 = 0 := by simp [sstar]
/-- The superstar commutes with finite sums. -/
theorem sstar_sum {κ : Type} (s : Finset κ) (f : κ → Fin A.N → ℂ) :
    A.sstar (∑ k ∈ s, f k) = ∑ k ∈ s, A.sstar (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sstar_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, sstar_add, ih, Finset.sum_insert hk]

/-- The trace is additive. -/
theorem τ_add (x y : Fin A.N → ℂ) : A.τ (x + y) = A.τ x + A.τ y := by simp [τ, dotProduct_add]
/-- The trace is homogeneous. -/
theorem τ_smul (c : ℂ) (x : Fin A.N → ℂ) : A.τ (c • x) = c * A.τ x := by simp [τ, dotProduct_smul]
/-- The trace distributes over finite sums. -/
theorem τ_sum {κ : Type} (s : Finset κ) (f : κ → Fin A.N → ℂ) :
    A.τ (∑ k ∈ s, f k) = ∑ k ∈ s, A.τ (f k) := by simp [τ, dotProduct_sum]

/-! ### Adjoints -/

/-- The inner product on coordinate vectors is `star x ⬝ᵥ y`. -/
theorem inner_def {n : Type} [Fintype n] (x y : n → ℂ) : inner x y = star x ⬝ᵥ y := rfl

/-- The inner product of `x` and `y` is the trace of `x⋆ * y`. -/
theorem inner_eq_τ (x y : Fin A.N → ℂ) : inner x y = A.τ (A.mul (A.sstar x) y) := (A.τ_form x y).symm

/-- The standard Hermitian inner product is conjugate symmetric. -/
theorem inner_conj {n : Type} [Fintype n] (x y : n → ℂ) : star (inner x y) = inner y x := by
  simp only [inner, dotProduct, star_sum, star_mul']
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- The left multiplication by `y` has adjoint the left multiplication by `y*`. -/
theorem inner_mul_left (x y z : Fin A.N → ℂ) : inner x (A.mul y z) = inner (A.mul (A.sstar y) x) z := by
  rw [inner_eq_τ, inner_eq_τ, A.sstar_mul, A.sstar_sstar, ← mul_assoc']

/-- The right multiplication by `y` has adjoint the right multiplication by `y*`. -/
theorem inner_mul_right (x y z : Fin A.N → ℂ) :
    inner x (A.mul z y) = inner (A.mul x (A.sstar y)) z := by
  rw [inner_eq_τ, inner_eq_τ, A.sstar_mul, A.sstar_sstar, ← mul_assoc', A.τ_mul_comm, ← mul_assoc']

/-- The star is antiunitary. -/
theorem inner_sstar (x y : Fin A.N → ℂ) : inner (A.sstar x) (A.sstar y) = inner y x := by
  rw [inner_eq_τ, A.sstar_sstar, A.τ_mul_comm, ← inner_eq_τ]

/-- The grading operator is self-adjoint. -/
theorem γ_inner (x y : Fin A.N → ℂ) : inner (A.γ *ᵥ x) y = inner x (A.γ *ᵥ y) := by
  simp only [inner, star_mulVec, A.γ_herm, dotProduct_mulVec]

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
