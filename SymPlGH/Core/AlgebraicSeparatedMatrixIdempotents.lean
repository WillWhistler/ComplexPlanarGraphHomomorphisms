module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Basic.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Algebraic entries of separated matrix idempotents

Each diagonal coefficient of an algebraic matrix on a nonzero
summand is algebraic. A product of its separating factors then
recovers the individual summand projector in the original basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "k" => algebraicClosure ℚ ℂ

/-- **An eigenvalue of an algebraic matrix is algebraic**: if `B * P = eigenvalue • P` for a nonzero matrix `P` and
a matrix `B` with algebraic entries, then the eigenvalue is algebraic. -/
theorem algebraic_of_eigenmatrix (B P : Matrix I I ℂ) (live : P ≠ 0)
    (eigenvalue : ℂ) (action : B * P = eigenvalue • P)
    (algebraic : ∀ i j, B i j ∈ k) : eigenvalue ∈ k := by
  obtain ⟨i,j,entry⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! h
    exact live (Matrix.ext h)
  have columnLive : P.col j ≠ 0 := fun h => entry (congrFun h i)
  let C : Matrix I I ℂ := Matrix.scalar I eigenvalue - B
  have kill : C * P = 0 := by
    rw [show C = eigenvalue • (1 : Matrix I I ℂ) - B from
        congrArg (· - B) (Matrix.smul_one_eq_diagonal eigenvalue).symm,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, action, sub_self]
  have detZero : C.det = 0 := by
    by_contra ne
    apply columnLive
    apply Matrix.eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero (mem_nonZeroDivisors_iff_ne_zero.mpr ne)
    funext x
    exact congrFun (congrFun kill x) j
  let T : Matrix I I k := Matrix.of fun i j => ⟨B i j, algebraic i j⟩
  have read : T.map (algebraMap k ℂ) = B := rfl
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.restrictScalars ℚ (S := k)
  refine ⟨T.charpoly, T.charpoly_monic.ne_zero, ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, read, Matrix.eval_charpoly]
  exact detZero

omit [DecidableEq I] in
private theorem entries_mul_mem {A B : Matrix I I ℂ}
    (a : ∀ i j, A i j ∈ k) (b : ∀ i j, B i j ∈ k) : ∀ i j, (A*B) i j ∈ k := by
  intro i j
  rw [Matrix.mul_apply]
  exact (k).sum_mem (fun s _ => (k).mul_mem (a i s) (b s j))

variable {A J : Type} [Fintype A]

/-- A finite resolving family is algebraic when algebraic matrices
act diagonally on it and distinguish all pairs of summands. -/
theorem algebraic_entries_of_separating_projectors
    (P : A → Matrix I I ℂ) (resolve : ∑ a, P a = 1) (live : ∀ a, P a ≠ 0)
    (B : J → Matrix I I ℂ) (bAlg : ∀ j i i', B j i i' ∈ k)
    (values : J → A → ℂ) (act : ∀ j a, B j * P a = values j a • P a)
    (separate : ∀ a b, a ≠ b → ∃ j, values j a ≠ values j b)
    (a : A) : ∀ i j, P a i j ∈ k := by
  have algValue (j : J) (b : A) : values j b ∈ k :=
    algebraic_of_eigenmatrix (B j) (P b) (live b) (values j b) (act j b) (bAlg j)
  let pick (b : {b : A // a ≠ b}) := Classical.choose (separate a b.val b.property)
  have differs (b : {b : A // a ≠ b}) : values (pick b) a ≠ values (pick b) b.val :=
    Classical.choose_spec (separate a b.val b.property)
  let factor (b : {b : A // a ≠ b}) : Matrix I I ℂ :=
    (values (pick b) a - values (pick b) b.val)⁻¹ •
      (B (pick b) - values (pick b) b.val • 1)
  let read (b : {b : A // a ≠ b}) (c : A) : ℂ :=
    (values (pick b) a - values (pick b) b.val)⁻¹ * (values (pick b) c - values (pick b) b.val)
  have factorRead (b : {b : A // a ≠ b}) (c : A) : factor b * P c = read b c • P c := by
    unfold factor read
    rw [Matrix.smul_mul, Matrix.sub_mul, act, Matrix.smul_mul, Matrix.one_mul, ← sub_smul, smul_smul]
  have factorAlg (b : {b : A // a ≠ b}) : ∀ i j, factor b i j ∈ k := by
    intro i j
    change (values (pick b) a - values (pick b) b.val)⁻¹ *
      (B (pick b) i j - values (pick b) b.val * (1 : Matrix I I ℂ) i j) ∈ k
    apply (k).mul_mem ((k).inv_mem ((k).sub_mem (algValue _ _) (algValue _ _)))
    apply (k).sub_mem (bAlg _ _ _)
    apply (k).mul_mem (algValue _ _)
    rw [Matrix.one_apply]
    split <;> first | exact (k).one_mem | exact (k).zero_mem
  let indices : List {b : A // a ≠ b} := Finset.univ.toList
  have productAlg (l : List {b : A // a ≠ b}) : ∀ i j, ((l.map factor).prod : Matrix I I ℂ) i j ∈ k := by
    induction l with
    | nil =>
      intro i j
      rw [List.map_nil, List.prod_nil, Matrix.one_apply]
      split <;> first | exact (k).one_mem | exact (k).zero_mem
    | cons b l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact entries_mul_mem (factorAlg b) ih
  have productRead (l : List {b : A // a ≠ b}) (c : A) :
      (l.map factor).prod * P c = ((l.map (fun b => read b c)).prod) • P c := by
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_mul, one_smul]
    | cons b l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, Matrix.mul_smul,
        factorRead, smul_smul, mul_comm]
      rfl
  have readSelf (b : {b : A // a ≠ b}) : read b a = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr (differs b))
  have readOther (b : {b : A // a ≠ b}) : read b b.val = 0 := by simp only [read, sub_self, mul_zero]
  have chosen (c : A) : (indices.map factor).prod * P c = if c = a then P a else 0 := by
    rw [productRead]
    by_cases h : c = a
    · subst c
      rw [ite_eq_left rfl]
      have product (l : List {b : A // a ≠ b}) : (l.map (fun b => read b a)).prod = 1 := by
        induction l with
        | nil => rfl
        | cons b l ih => rw [List.map_cons, List.prod_cons, readSelf, ih, one_mul]
      rw [product, one_smul]
    · rw [ite_eq_right h]
      have zeroMem : 0 ∈ indices.map (fun b => read b c) :=
        List.mem_map.mpr ⟨⟨c, Ne.symm h⟩, by simp [indices], readOther ⟨c, Ne.symm h⟩⟩
      have productZero (l : List ℂ) (mem : 0 ∈ l) : l.prod = 0 := by
        induction l with
        | nil => exact (List.not_mem_nil mem).elim
        | cons x l ih =>
          rcases List.mem_cons.mp mem with same | next
          · subst x
            rw [List.prod_cons, zero_mul]
          · rw [List.prod_cons, ih next, mul_zero]
      rw [productZero _ zeroMem, zero_smul]
  have projected : (indices.map factor).prod = P a := by
    calc
      _ = (indices.map factor).prod * ∑ c, P c := by rw [resolve, Matrix.mul_one]
      _ = ∑ c, (indices.map factor).prod * P c := Matrix.mul_sum _ _ _
      _ = _ := by simp only [chosen, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← projected]
  exact productAlg indices

end SymPlGH
