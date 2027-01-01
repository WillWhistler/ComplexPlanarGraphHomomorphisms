module

public import SymPlGH.Core.Finite.FiniteTensor
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Dual charts for deterministic cable maps

A fixed strand has an inclusion column and a dual reader for
each logical state. The same chart on a whole cable is the
product over its ordered positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical BigOperators

variable {C O F : Type} [Field F] {a b c d : ℕ}

/-- The tensor-product row of one chosen strand chart. -/
def cableChartRow (row : O → C → F) (labels : Fin a → O) (pins : Fin a → C) : F :=
  ∏ i : Fin a, row (labels i) (pins i)

/-- The cable chart row of a concatenation is the product of the cable chart rows. -/
theorem cableChartRow_append (row : O → C → F)
    (x : Fin a → O) (y : Fin b → O) (p : Fin a → C) (q : Fin b → C) :
    cableChartRow row (Fin.append x y) (Fin.append p q) =
      cableChartRow row x p * cableChartRow row y q := by
  rw [cableChartRow, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, cableChartRow]

variable [Fintype C]

/-- The complete product chart retains the given exact duality. -/
theorem cableChartRow_dual [DecidableEq O] (read write : O → C → F)
    (dual : ∀ i j, (∑ x : C, read i x * write j x) = if i = j then 1 else 0)
    (labels others : Fin a → O) :
    (∑ pins : Fin a → C, cableChartRow read labels pins * cableChartRow write others pins) =
      if labels = others then 1 else 0 := by
  simp only [cableChartRow, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin a) (x : C) => read (labels i) x * write (others i) x)]
  simp only [dual]
  by_cases same : labels = others
  · subst others
    simp
  · obtain ⟨i, off⟩ := not_forall.mp (fun h : ∀ i, labels i = others i => same (funext h))
    rw [ite_eq_right same, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right off)]

variable [Fintype O]

/-- The physical lift of a deterministic map on logical assignments.
Every input has exactly one assigned target. -/
def cableChartRoute (read write : O → C → F)
    (route : (Fin a → O) → (Fin b → O)) :
    Matrix (Fin b → C) (Fin a → C) F :=
  Matrix.of fun y x => ∑ label : Fin a → O, cableChartRow write (route label) y * cableChartRow read label x

omit [Fintype C] in
/-- An arity equality reindexes only the two original slot lists. -/
theorem cableChartRoute_cast (read write : O → C → F) (ha : c = a) (hb : d = b)
    (route : (Fin a → O) → (Fin b → O)) (y : Fin d → C) (x : Fin c → C) :
    cableChartRoute read write
      (fun i => route (i ∘ Fin.cast ha.symm) ∘ Fin.cast hb) y x =
      cableChartRoute read write route (y ∘ Fin.cast hb.symm) (x ∘ Fin.cast ha.symm) := by
  subst a b
  rfl

/-- The exact matrix of a deterministic map on finite labels. -/
def deterministicCableMatrix {I J : Type} [DecidableEq J] (f : I → J) : Matrix J I F :=
  fun j i => if j = f i then 1 else 0

private theorem deterministicCableMatrix_mul {I J H : Type} [Fintype J] [DecidableEq J] [DecidableEq H]
    (g : J → H) (f : I → J) :
    (deterministicCableMatrix (F := F) g) * deterministicCableMatrix f =
      deterministicCableMatrix (g ∘ f) := by
  ext h i
  simp only [Matrix.mul_apply, deterministicCableMatrix, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Function.comp_apply]

private def cableReadMatrix (read : O → C → F) (n : ℕ) :
    Matrix (Fin n → O) (Fin n → C) F :=
  Matrix.of (cableChartRow read)

private def cableWriteMatrix (write : O → C → F) (n : ℕ) :
    Matrix (Fin n → C) (Fin n → O) F :=
  Matrix.of (fun x tag => cableChartRow write tag x)

omit [Fintype C] in
private theorem cableChartRoute_eq [DecidableEq O]
    (read write : O → C → F) (route : (Fin a → O) → (Fin b → O)) :
    cableChartRoute read write route =
      cableWriteMatrix write b * deterministicCableMatrix route * cableReadMatrix read a := by
  ext y x
  simp only [cableChartRoute, Matrix.mul_apply, cableReadMatrix, cableWriteMatrix,
    Matrix.of_apply, deterministicCableMatrix, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Gluing two paid chart maps contracts the complete shared
code once. Off-code physical colours disappear by duality. -/
theorem cableChartRoute_comp [DecidableEq O]
    (read write : O → C → F)
    (dual : ∀ i j, (∑ x : C, read i x * write j x) = if i = j then 1 else 0)
    (first : (Fin a → O) → (Fin b → O))
    (second : (Fin b → O) → (Fin c → O)) :
    cableChartRoute read write second * cableChartRoute read write first =
      cableChartRoute read write (second ∘ first) := by
  have middle : cableReadMatrix read b * cableWriteMatrix write b = 1 := by
    ext y z
    rw [Matrix.one_apply, Matrix.mul_apply]
    exact cableChartRow_dual read write dual y z
  rw [cableChartRoute_eq read write second, cableChartRoute_eq read write first,
    cableChartRoute_eq read write (second ∘ first)]
  calc
    _ = cableWriteMatrix write c *
        (deterministicCableMatrix second * ((cableReadMatrix read b * cableWriteMatrix write b) *
          deterministicCableMatrix first)) * cableReadMatrix read a := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [middle, Matrix.one_mul, deterministicCableMatrix_mul]

/-- Apply two independent logical routes in their original positions. -/
def cableParallelRoute (first : (Fin a → O) → (Fin b → O))
    (second : (Fin c → O) → (Fin d → O)) (pins : Fin (a+c) → O) : Fin (b+d) → O :=
  Fin.append (first (pins ∘ Fin.castAdd c)) (second (pins ∘ Fin.natAdd a))

omit [Fintype O] in
/-- The parallel route of a concatenation concatenates the routes. -/
theorem cableParallelRoute_append (first : (Fin a → O) → (Fin b → O))
    (second : (Fin c → O) → (Fin d → O)) (p : Fin a → O) (q : Fin c → O) :
    cableParallelRoute first second (Fin.append p q) = Fin.append (first p) (second q) := by
  unfold cableParallelRoute
  rw [show Fin.append p q ∘ Fin.castAdd c = p from funext (Fin.append_left _ _)]
  rw [show Fin.append p q ∘ Fin.natAdd a = q from funext (Fin.append_right _ _)]

omit [Fintype C] in
set_option backward.isDefEq.respectTransparency false in
/-- Disjoint placement multiplies the exact lifted tables. -/
theorem cableChartRoute_parallel (read write : O → C → F)
    (first : (Fin a → O) → (Fin b → O)) (second : (Fin c → O) → (Fin d → O))
    (x₀ : Fin a → C) (x₁ : Fin c → C) (y₀ : Fin b → C) (y₁ : Fin d → C) :
    cableChartRoute read write (cableParallelRoute first second) (Fin.append y₀ y₁) (Fin.append x₀ x₁) =
      cableChartRoute read write first y₀ x₀ * cableChartRoute read write second y₁ x₁ := by
  simp only [cableChartRoute, Matrix.of_apply]
  rw [← Equiv.sum_comp (Fin.appendEquiv a c), Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  change cableChartRow write (cableParallelRoute first second (Fin.append p q)) (Fin.append y₀ y₁) *
    cableChartRow read (Fin.append p q) (Fin.append x₀ x₁) = _
  rw [cableParallelRoute_append, cableChartRow_append, cableChartRow_append]
  ring

end SymPlGH.TwoSorted
