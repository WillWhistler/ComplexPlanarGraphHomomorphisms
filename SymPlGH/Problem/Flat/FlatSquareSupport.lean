module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Card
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Support components of a matrix and its square

A symmetric support with regular row size and maximal nonempty
neighbourhood intersections has equal neighbourhoods along every
occupied entry of the matrix square. Equality of the two supports
then gives full blocks, including their diagonals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix

variable {I : Type*} [Fintype I]

/-- The nonzero entries in a row, with its diagonal included. -/
def matrixRowSupport {K : Type*} [Zero K] (M : Matrix I I K) (x : I) : Finset I :=
  Finset.univ.filter (fun y => M x y ≠ 0)

/-- `y` is in the row support of `M` at `x` exactly when `M x y ≠ 0`. -/
@[simp] theorem mem_matrixRowSupport {K : Type*} [Zero K] (M : Matrix I I K) (x y : I) :
    y ∈ matrixRowSupport M x ↔ M x y ≠ 0 := by simp [matrixRowSupport]

/-- Complete support blocks follow from two elementary properties:
intersecting neighbourhoods agree, and multiplication by itself
preserves support. The theorem allows arbitrary complex entries. -/
theorem matrixSupport_eq_of_flatIntersections
    (M : Matrix I I ℂ)
    (symmetric : ∀ x y, M x y ≠ 0 ↔ M y x ≠ 0)
    (width : ℕ) (widthPos : 0 < width)
    (regular : ∀ x, (matrixRowSupport M x).card = width)
    (intersection : ∀ x y, (matrixRowSupport M x ∩ matrixRowSupport M y).Nonempty →
      (matrixRowSupport M x ∩ matrixRowSupport M y).card = width)
    (squareSupport : ∀ x y, (M * M) x y ≠ 0 ↔ M x y ≠ 0) :
    ∀ x y, M x y ≠ 0 ↔ matrixRowSupport M x = matrixRowSupport M y := by
  have forward (x y : I) (live : M x y ≠ 0) :
      matrixRowSupport M x = matrixRowSupport M y := by
    have square := (squareSupport x y).mpr live
    rw [Matrix.mul_apply] at square
    obtain ⟨z, _, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero square
    have both : (matrixRowSupport M x ∩ matrixRowSupport M y).Nonempty := by
      refine ⟨z, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (mem_matrixRowSupport M x z).mpr (left_ne_zero_of_mul nonzero)
      · exact (mem_matrixRowSupport M y z).mpr ((symmetric z y).mp
          (right_ne_zero_of_mul nonzero))
    have sizes := intersection x y both
    have left : matrixRowSupport M x ∩ matrixRowSupport M y = matrixRowSupport M x :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [sizes, regular])
    have right : matrixRowSupport M x ∩ matrixRowSupport M y = matrixRowSupport M y :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [sizes, regular])
    exact left.symm.trans right
  have diagonal (x : I) : x ∈ matrixRowSupport M x := by
    have nonempty : (matrixRowSupport M x).Nonempty :=
      Finset.card_pos.mp (regular x ▸ widthPos)
    obtain ⟨y, hy⟩ := nonempty
    have live := (mem_matrixRowSupport M x y).mp hy
    rw [forward x y live]
    exact (mem_matrixRowSupport M y x).mpr ((symmetric x y).mp live)
  intro x y
  exact ⟨forward x y, fun eq => (mem_matrixRowSupport M x y).mp (eq.symm ▸ diagonal y)⟩

/-- The entrywise squared modulus of a complex matrix. -/
def matrixSquaredModulus (M : Matrix I I ℂ) : Matrix I I ℝ :=
  fun i j => ‖M i j‖ ^ 2

/-- A common modulus on occupied entries and a common row squared
norm give regular support. Flat nonzero entries of the squared
modulus square force each nonempty neighbourhood intersection to
have full size. -/
theorem matrixSupport_eq_of_flatSquaredModulus
    [Nonempty I] (M : Matrix I I ℂ)
    (c : ℝ) (positive : 0 < c)
    (entry : ∀ x y, M x y ≠ 0 → ‖M x y‖ = c)
    (r : ℝ) (rowPositive : 0 < r) (rowSquare : ∀ x, ∑ y, ‖M x y‖ ^ 2 = r)
    (symmetric : ∀ x y, M x y ≠ 0 ↔ M y x ≠ 0)
    (flat : ∀ x y, (matrixSquaredModulus M * matrixSquaredModulus M) x y ≠ 0 →
        (matrixSquaredModulus M * matrixSquaredModulus M) x y =
          (matrixSquaredModulus M * matrixSquaredModulus M) x x)
    (squareSupport : ∀ x y, (M * M) x y ≠ 0 ↔ M x y ≠ 0) :
    ∃ k : ℕ, 0 < k ∧
      (∀ x, (matrixRowSupport M x).card = k) ∧
      (∀ x y, M x y ≠ 0 ↔ matrixRowSupport M x = matrixRowSupport M y) := by
  let S := matrixSquaredModulus M
  let N := matrixRowSupport M
  have squared (x y : I) : S x y = if y ∈ N x then c ^ 2 else 0 := by
    by_cases live : M x y ≠ 0
    · change ‖M x y‖ ^ 2 = _
      rw [ite_eq_left ((mem_matrixRowSupport M x y).mpr live), entry x y live]
    · change ‖M x y‖ ^ 2 = _
      rw [ite_eq_right (fun h => live ((mem_matrixRowSupport M x y).mp h))]
      simp [not_ne_iff.mp live]
  have rowSum (x : I) : (∑ y, S x y) = (N x).card * c ^ 2 := by
    simp only [squared, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have sx (x : I) : ((N x).card : ℝ) * c ^ 2 = r := (rowSum x).symm.trans (rowSquare x)
  let x₀ : I := Classical.choice inferInstance
  let k := (N x₀).card
  have kpos : 0 < k := Nat.pos_of_ne_zero (fun hz => by
    have h := sx x₀
    change (k : ℝ) * c ^ 2 = r at h
    simp only [hz, Nat.cast_zero, zero_mul] at h
    exact rowPositive.ne' h.symm)
  have regular (x : I) : (N x).card = k := by
    exact Nat.cast_injective (R := ℝ)
      (mul_right_cancel₀ (pow_ne_zero _ positive.ne') ((sx x).trans (sx x₀).symm))
  have product (x y : I) :
      (S * S) x y = ((N x ∩ N y).card : ℝ) * (c ^ 2 * c ^ 2) := by
    rw [Matrix.mul_apply]
    have factor (z : I) : S x z * S z y =
        if z ∈ N x ∩ N y then c ^ 2 * c ^ 2 else 0 := by
      have back : y ∈ N z ↔ z ∈ N y := by
        change y ∈ matrixRowSupport M z ↔ z ∈ matrixRowSupport M y
        simpa only [mem_matrixRowSupport] using symmetric z y
      rw [squared x z, squared z y]
      simp only [Finset.mem_inter, back]
      by_cases left : z ∈ N x <;> by_cases right : z ∈ N y <;> simp [left, right]
    simp only [factor, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have intersection (x y : I) (live : (N x ∩ N y).Nonempty) :
      (N x ∩ N y).card = k := by
    have scale : c ^ 2 * c ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ positive.ne') (pow_ne_zero _ positive.ne')
    have supports : (S * S) x y ≠ 0 := by
      rw [product]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr live).ne') scale
    have eq := flat x y supports
    change (S * S) x y = (S * S) x x at eq
    rw [product, product, Finset.inter_self, regular x] at eq
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ scale eq)
  exact ⟨k, kpos, regular, matrixSupport_eq_of_flatIntersections M symmetric k kpos regular
    intersection squareSupport⟩

end SymPlGH.TwoSorted
