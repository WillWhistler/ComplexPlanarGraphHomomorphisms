module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Monomial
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
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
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
# Diagonal conjugation by a Hadamard matrix

The weighted column kernel is a similarity after division by the
Hadamard order. Its products and powers therefore read the
pointwise products and powers of the row weights.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The column two-path with a weight on each row. -/
def weightedHadamardKernel (W : Matrix I I ℂ) (v : I → ℂ) : Matrix I I ℂ :=
  Wᵀ * Matrix.diagonal v * (Wᵀ)ᴴ

/-- The weighted Hadamard kernel at `(i, j)` is `∑ₓ v x W(x, i) conj W(x, j)`. -/
@[simp] theorem weightedHadamardKernel_apply
    (W : Matrix I I ℂ) (v : I → ℂ) (i j : I) :
    weightedHadamardKernel W v i j = ∑ x, v x * (W x i * star (W x j)) := by
  rw [weightedHadamardKernel, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The conjugate transpose of a weighted Hadamard kernel is the kernel of the conjugate weights. -/
@[simp] theorem weightedHadamardKernel_conjTranspose
    (W : Matrix I I ℂ) (v : I → ℂ) :
    (weightedHadamardKernel W v)ᴴ = weightedHadamardKernel W (fun i => star (v i)) := by
  simp only [weightedHadamardKernel, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

/-- For a Hadamard matrix, the product of two weighted kernels is the order times the kernel of the
    pointwise product of the weights. -/
theorem weightedHadamardKernel_mul
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (v w : I → ℂ) :
    weightedHadamardKernel W v * weightedHadamardKernel W w =
      (Fintype.card I : ℂ) • weightedHadamardKernel W (fun i => v i * w i) := by
  let U := Wᵀ
  have hU : U.IsHadamard := hadamard.transpose
  let V := Matrix.diagonal v
  let Z := Matrix.diagonal w
  change (U * V * Uᴴ) * (U * Z * Uᴴ) =
    (Fintype.card I : ℂ) • (U * Matrix.diagonal (fun i => v i * w i) * Uᴴ)
  calc
    _ = U * V * (Uᴴ * U) * Z * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = (Fintype.card I : ℂ) • (U * (V * Z) * Uᴴ) := by
      rw [hU.conjTranspose_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc U V Z]
    _ = _ := by rw [show V * Z = Matrix.diagonal (fun i => v i * w i) from Matrix.diagonal_mul_diagonal _ _]

/-- For a Hadamard matrix, the unit-weighted kernel is the size times the identity. -/
theorem weightedHadamardKernel_one (W : Matrix I I ℂ) (hadamard : W.IsHadamard) :
    weightedHadamardKernel W (fun _ => 1) = (Fintype.card I : ℂ) • (1 : Matrix I I ℂ) := by
  rw [weightedHadamardKernel, Matrix.diagonal_one, Matrix.mul_one]
  exact hadamard.transpose.mul_conjTranspose

/-- Unit row weights give the same row Gram scale at every colour. -/
theorem weightedHadamardKernel_mul_conjTranspose
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (v : I → ℂ)
    (unit : ∀ x, v x * star (v x) = 1) :
    weightedHadamardKernel W v * (weightedHadamardKernel W v)ᴴ =
      ((Fintype.card I : ℂ) ^ 2) • (1 : Matrix I I ℂ) := by
  rw [weightedHadamardKernel_conjTranspose, weightedHadamardKernel_mul W hadamard]
  simp only [unit, weightedHadamardKernel_one W hadamard, smul_smul, pow_two]

/-- The weighted column kernel at a positive matrix power reads the
same power of the original row weights. -/
theorem weightedHadamardKernel_pow_succ
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (v : I → ℂ) (m : ℕ) :
    (weightedHadamardKernel W v) ^ (m + 1) =
      ((Fintype.card I : ℂ) ^ m) • weightedHadamardKernel W (fun x => v x ^ (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ (m + 1), ih, Matrix.smul_mul, weightedHadamardKernel_mul W hadamard,
      smul_smul, ← pow_succ]
    congr 2

/-- The diagonal is the sum of the row weights, independently of the
chosen column. -/
theorem weightedHadamardKernel_diagonal
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (v : I → ℂ) (i : I) :
    weightedHadamardKernel W v i i = ∑ x, v x := by
  simp only [weightedHadamardKernel_apply,
    fun x => Unitary.mul_star_self_of_mem (hadamard.apply_mem x i), mul_one]

/-- The common row squared norm of the weighted column kernel. -/
theorem weightedHadamardKernel_rowSquare
    (W : Matrix I I ℂ) (hadamard : W.IsHadamard) (v : I → ℂ)
    (unit : ∀ x, v x * star (v x) = 1) (i : I) :
    ∑ j, ‖weightedHadamardKernel W v i j‖ ^ 2 = (Fintype.card I : ℝ) ^ 2 := by
  have h := congrFun (congrFun (weightedHadamardKernel_mul_conjTranspose W hadamard v unit) i) i
  change (weightedHadamardKernel W v * (weightedHadamardKernel W v)ᴴ) i i =
    ((Fintype.card I : ℂ) ^ 2) • (1 : Matrix I I ℂ) i i at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    Matrix.one_apply_eq, mul_one] at h
  simp_rw [Complex.star_def, Complex.mul_conj'] at h
  exact_mod_cast h

end SymPlGH.TwoSorted
