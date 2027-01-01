module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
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
# The centre Gram of a graded matrix block

The coordinates are the matrix units, ordered as `(row, column)`.
The counit is the matrix width times ordinary trace, so the
coproduct is the transpose of multiplication divided by that width.
The reversed centre diagram moves parity to the first output of
the Koszul crossing. This order is the one obtained by transporting
the source adjoint diagram by a symmetric tensor functor.
-/

public section

namespace SymPlGH.MatrixBlock

open Matrix
open scoped Kronecker

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Matrix-unit multiplication in the ordered pair of input slots. -/
@[expose] def product : Matrix (I × I) ((I × I) × (I × I)) ℂ :=
  of fun out slots =>
    if slots.1.2 = slots.2.1 ∧ (slots.1.1, slots.2.2) = out then 1 else 0

/-- The matrix identity in matrix-unit coordinates. -/
@[expose] def unit : I × I → ℂ := fun ij => if ij.1 = ij.2 then 1 else 0

/-- The coproduct for the counit `card I * Matrix.trace`. -/
@[expose] def coproduct : Matrix ((I × I) × (I × I)) (I × I) ℂ :=
  (Fintype.card I : ℂ)⁻¹ • productᵀ

/-- The parity of a matrix unit is the sum of its two basis grades. -/
@[expose] def odd (grade : I → Bool) (ij : I × I) : Bool := xor (grade ij.1) (grade ij.2)

/-- Parity on the first slot, tensored with the identity on the second. -/
@[expose] def firstParity (grade : I → Bool) :
    Matrix ((I × I) × (I × I)) ((I × I) × (I × I)) ℂ :=
  (diagonal fun x => if odd grade x then (-1 : ℂ) else 1) ⊗ₖ
    (1 : Matrix (I × I) (I × I) ℂ)

/-- The signed swap in the homogeneous matrix-unit basis. -/
@[expose] def crossing (grade : I → Bool) :
    Matrix ((I × I) × (I × I)) ((I × I) × (I × I)) ℂ :=
  of fun out slots =>
    if out = slots.swap then (if odd grade slots.1 && odd grade slots.2 then -1 else 1) else 0

/-- The centre projection diagram, with parity before crossing. -/
@[expose] def centre (grade : I → Bool) : Matrix (I × I) (I × I) ℂ :=
  product (I := I) * crossing grade * firstParity grade * coproduct (I := I)

/-- The reversal of the centre diagram, with parity after crossing. -/
@[expose] def centreReversed (grade : I → Bool) : Matrix (I × I) (I × I) ℂ :=
  product (I := I) * firstParity grade * crossing grade * coproduct (I := I)

private theorem sum_product_coeff (T : (I × I) × (I × I) → ℂ) (a b : I) :
    (∑ x, product (a, b) x * T x) = ∑ j, T ((a, j), (j, b)) := by
  have term (i j k l : I) :
      product (a, b) ((i, j), (k, l)) * T ((i, j), (k, l)) =
        if i = a then if j = k then if l = b then T ((i, j), (k, l)) else 0 else 0 else 0 := by
    by_cases ha : i = a <;> by_cases hj : j = k <;> by_cases hb : l = b <;>
      simp [product, ha, hj, hb]
  simp_rw [Fintype.sum_prod_type, term]
  simp

/-- `T` times the coproduct at `(r, (a, b))` is `(card I)⁻¹ * ∑ j, T r ((a, j), (j, b))`. -/
theorem mul_coproduct_apply {R : Type*} (T : Matrix R ((I × I) × (I × I)) ℂ)
    (r : R) (a b : I) :
    (T * coproduct (I := I)) r (a, b) = (Fintype.card I : ℂ)⁻¹ * ∑ j, T r ((a, j), (j, b)) := by
  rw [coproduct, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, mul_comm (T r _)]
  rw [sum_product_coeff]

private theorem mul_firstParity_apply {R : Type*}
    (T : Matrix R ((I × I) × (I × I)) ℂ) (grade : I → Bool)
    (r : R) (x : (I × I) × (I × I)) :
    (T * firstParity grade) r x = T r x * (if odd grade x.1 then -1 else 1) := by
  rw [firstParity, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
    Matrix.mul_diagonal]
  simp

private theorem mul_crossing_apply {R : Type*}
    (T : Matrix R ((I × I) × (I × I)) ℂ) (grade : I → Bool)
    (r : R) (x : (I × I) × (I × I)) :
    (T * crossing grade) r x =
      T r x.swap * (if odd grade x.1 && odd grade x.2 then -1 else 1) := by
  simp [Matrix.mul_apply, crossing, mul_ite]

omit [Fintype I] [DecidableEq I] in
private theorem parity_diag_cancel (grade : I → Bool) (a j : I) :
    ((if odd grade (a, j) && odd grade (j, a) then -1 else 1) : ℂ) *
        (if odd grade (a, j) then -1 else 1) = 1 ∧
      ((if odd grade (j, a) then -1 else 1) : ℂ) *
        (if odd grade (a, j) && odd grade (j, a) then -1 else 1) = 1 := by
  cases ha : grade a <;> cases hj : grade j <;> simp [odd, ha, hj]

private theorem sum_eq_diagonal (i j : I) :
    (∑ k : I, if k = i ∧ k = j then (1 : ℂ) else 0) = unit (i, j) := by
  by_cases hij : i = j
  · subst j
    simp [unit]
  · have offDiagonal (k : I) : ¬ (k = i ∧ k = j) := fun ⟨hi, hj⟩ => hij (hi.symm.trans hj)
    simp [unit, hij, offDiagonal]

/-- Both orders of the parity and crossing produce the same matrix:
the projection onto the identity with width-normalized ordinary
trace as its scalar coefficient. -/
theorem centre_eq (grade : I → Bool) :
    centre grade = (Fintype.card I : ℂ)⁻¹ • vecMulVec unit unit ∧
      centreReversed grade = (Fintype.card I : ℂ)⁻¹ • vecMulVec unit unit := by
  constructor
  · ext ⟨i, j⟩ ⟨a, b⟩
    rw [centre, mul_coproduct_apply]
    simp only [mul_firstParity_apply, mul_crossing_apply, Prod.swap_prod_mk]
    have entry (k : I) : product (i, j) ((k, b), (a, k)) =
        if b = a ∧ k = i ∧ k = j then 1 else 0 := by simp [product]
    by_cases hab : a = b
    · subst b
      simp_rw [entry, mul_assoc, (parity_diag_cancel grade a _).1, mul_one, true_and]
      rw [sum_eq_diagonal]
      simp [unit, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [entry, unit, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hab, Ne.symm hab]
  · ext ⟨i, j⟩ ⟨a, b⟩
    rw [centreReversed, mul_coproduct_apply]
    simp only [mul_crossing_apply, mul_firstParity_apply, Prod.swap_prod_mk]
    have entry (k : I) : product (i, j) ((k, b), (a, k)) =
        if b = a ∧ k = i ∧ k = j then 1 else 0 := by simp [product]
    by_cases hab : a = b
    · subst b
      simp_rw [entry, mul_assoc, (parity_diag_cancel grade a _).2, mul_one, true_and]
      rw [sum_eq_diagonal]
      simp [unit, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [entry, unit, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hab, Ne.symm hab]

/-- The tensor square of the unit. -/
def tensorUnit : (I × I) × (I × I) → ℂ := fun slots => unit slots.1 * unit slots.2

/-- Compress multiplication at both inputs and its output. -/
@[expose] def centreProduct (grade : I → Bool) : Matrix (I × I) ((I × I) × (I × I)) ℂ :=
  centre grade * product * (centre grade ⊗ₖ centre grade)

/-- Reverse the entire compressed product diagram. -/
@[expose] def centreCoproduct (grade : I → Bool) : Matrix ((I × I) × (I × I)) (I × I) ℂ :=
  (centreReversed grade ⊗ₖ centreReversed grade) * coproduct * centreReversed grade

omit [Fintype I] in
/-- The unit is a nonzero eigenvector for the inverse block dimension. -/
theorem unit_ne_zero [Nonempty I] : (unit : I × I → ℂ) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro zero
  simpa [unit] using congrFun zero (i, i)

private def transposeUnits : Matrix (I × I) (I × I) ℂ :=
  of fun x y => if x = y.swap then 1 else 0

/-- The pairing for the counit `card I * Matrix.trace` applied to the
ordered product of two matrix units. -/
def tracePairing : Matrix (I × I) (I × I) ℂ :=
  (Fintype.card I : ℂ) • transposeUnits

/-- The trace pairing of the matrix block is `|I|` times a sum over the diagonal products. -/
theorem tracePairing_apply (x y : I × I) :
    tracePairing x y = (Fintype.card I : ℂ) * ∑ i : I, product (i, i) (x, y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [tracePairing, Matrix.smul_apply, smul_eq_mul, transposeUnits, Matrix.of_apply,
    Prod.swap_prod_mk, Prod.mk.injEq]
  congr 1
  by_cases linked : b = c
  · subst c
    by_cases closed : a = d
    · subst d
      simp [product]
    · have offDiagonal (i : I) : ¬ (a = i ∧ d = i) := fun ⟨h₁, h₂⟩ =>
        closed (h₁.trans h₂.symm)
      simp [product, closed, offDiagonal]
  · simp [product, linked]

end

end SymPlGH.MatrixBlock
