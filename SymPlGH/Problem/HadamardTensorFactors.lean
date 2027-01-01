module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Orthogonality of Hadamard tensor factors

A Kronecker product with unit-modulus factors can be Hadamard only
when each factor is Hadamard. Reading its row Gram on a diagonal
entry of one factor cancels that factor's positive order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix Kronecker

private theorem left_isHadamard_of_unitaryKronecker
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y]
    (A : Matrix X X ℂ) (B : Matrix Y Y ℂ)
    (unitA : ∀ i j, A i j ∈ unitary ℂ) (unitB : ∀ i j, B i j ∈ unitary ℂ)
    (hadamard : (A ⊗ₖ B).IsHadamard) : A.IsHadamard := by
  let y : Y := Classical.choice inferInstance
  have xCard : (Fintype.card X : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have yCard : (Fintype.card Y : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have diagB : (B * Bᴴ) y y = (Fintype.card Y : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Unitary.mul_star_self_of_mem (unitB y _),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have gram := hadamard.mul_conjTranspose
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] at gram
  apply Matrix.IsHadamard.of_mul_conjTranspose unitA ?_ (isRegular_iff_ne_zero.mpr xCard)
  ext i j
  have unitEntry : (1 : Matrix (X × Y) (X × Y) ℂ) (i, y) (j, y) =
      (1 : Matrix X X ℂ) i j := by
    simp [Matrix.one_apply]
  have read := congrArg (fun M : Matrix (X × Y) (X × Y) ℂ => M (i, y) (j, y)) gram
  simp only [Matrix.kronecker_apply, diagB, Matrix.smul_apply, unitEntry, Fintype.card_prod,
    Nat.cast_mul, smul_eq_mul] at read
  apply mul_right_cancel₀ yCard
  rw [read, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Recover the Hadamard laws of both unit-modulus factors. -/
theorem hadamardFactors_of_unitaryKronecker
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y]
    (A : Matrix X X ℂ) (B : Matrix Y Y ℂ)
    (unitA : ∀ i j, A i j ∈ unitary ℂ) (unitB : ∀ i j, B i j ∈ unitary ℂ)
    (hadamard : (A ⊗ₖ B).IsHadamard) : A.IsHadamard ∧ B.IsHadamard := by
  refine ⟨left_isHadamard_of_unitaryKronecker A B unitA unitB hadamard, ?_⟩
  have swap : Matrix.reindex (Equiv.prodComm X Y) (Equiv.prodComm X Y) (A ⊗ₖ B) =
      B ⊗ₖ A := by
    ext ⟨y, x⟩ ⟨y', x'⟩
    exact mul_comm (A x x') (B y y')
  have other := hadamard.reindex (Equiv.prodComm X Y) (Equiv.prodComm X Y)
  rw [swap] at other
  exact left_isHadamard_of_unitaryKronecker B A unitB unitA other


/-- Dephased factors in an exact field inherit the Hadamard laws
under the chosen complex embedding. Unit modulus can be read on
the two anchor sections of the original table. -/
theorem hadamardFactors_of_exactTensor
    {F : Type} [Field F] {q m n : ℕ} (embed : F →+* ℂ)
    (H : Matrix (Fin q) (Fin q) F) (hadamard : (H.map embed).IsHadamard)
    (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin n) (Fin n) F)
    (row col : Fin q ≃ Fin m × Fin n) (i₀ j₀ : Fin q)
    (anchorA : A (row i₀).1 (col j₀).1 = 1) (anchorB : B (row i₀).2 (col j₀).2 = 1)
    (tensor : ∀ i j, H i j = A (row i).1 (col j).1 * B (row i).2 (col j).2) :
    (A.map embed).IsHadamard ∧ (B.map embed).IsHadamard := by
  let : Nonempty (Fin m) := ⟨(row i₀).1⟩
  let : Nonempty (Fin n) := ⟨(row i₀).2⟩
  have exactProduct : Matrix.reindex row col (H.map embed) = (A.map embed) ⊗ₖ (B.map embed) := by
    ext x y
    change embed (H (row.symm x) (col.symm y)) = embed (A x.1 y.1) * embed (B x.2 y.2)
    simp only [tensor, Equiv.apply_symm_apply, map_mul]
  have unitA (a b : Fin m) : (A.map embed) a b ∈ unitary ℂ := by
    change embed (A a b) ∈ unitary ℂ
    have h := hadamard.apply_mem (row.symm (a, (row i₀).2)) (col.symm (b, (col j₀).2))
    change embed (H (row.symm (a, (row i₀).2)) (col.symm (b, (col j₀).2))) ∈ unitary ℂ at h
    simpa only [tensor, Equiv.apply_symm_apply, anchorB, mul_one] using h
  have unitB (a b : Fin n) : (B.map embed) a b ∈ unitary ℂ := by
    change embed (B a b) ∈ unitary ℂ
    have h := hadamard.apply_mem (row.symm ((row i₀).1, a)) (col.symm ((col j₀).1, b))
    change embed (H (row.symm ((row i₀).1, a)) (col.symm ((col j₀).1, b))) ∈ unitary ℂ at h
    simpa only [tensor, Equiv.apply_symm_apply, anchorA, one_mul] using h
  have res := hadamard.reindex row col
  rw [exactProduct] at res
  exact hadamardFactors_of_unitaryKronecker (A.map embed) (B.map embed) unitA unitB res

end SymPlGH.TwoSorted
