module

public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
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
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.TypeStar
/-!
# Two-shore phase twin-lift value

The edge phases separate from the base colours when every vertex
field is constant on each phase fibre. Summing the phase fibres then
imposes the exact degree-divisibility conditions.
The graph may have parallel edges or isolated vertices.
-/

@[expose] public section

open scoped Classical BigOperators

variable {K U V L R A B : Type*}
  [CommSemiring K]
  [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]
  [Fintype L] [Fintype R] [Fintype A] [Fintype B]

private theorem separable
    (f : (U → L) → (V → R) → K)
    (g : (U → A) → K) (h : (V → B) → K) :
    (∑ la : U → L × A,
      ∑ rb : V → R × B,
        f (fun u => (la u).1) (fun v => (rb v).1) *
          g (fun u => (la u).2) * h (fun v => (rb v).2)) =
      (∑ l : U → L, ∑ r : V → R, f l r) *
        (∑ a : U → A, g a) * (∑ b : V → B, h b) := by
  classical
  let eL : (U → L × A) ≃ (U → L) × (U → A) :=
    Equiv.arrowProdEquivProdArrow U (fun _ => L) (fun _ => A)
  let eR : (V → R × B) ≃ (V → R) × (V → B) :=
    Equiv.arrowProdEquivProdArrow V (fun _ => R) (fun _ => B)
  calc
    _ = ∑ x : (U → L) × (U → A),
          ∑ y : (V → R) × (V → B),
            f x.1 y.1 * g x.2 * h y.2 := by
          apply Fintype.sum_equiv eL
          intro la
          apply Fintype.sum_equiv eR
          intro rb
          rfl
    _ = _ := by
          simp only [Fintype.sum_prod_type]
          have inner (l : U → L) (r : V → R) :
              (∑ a : U → A, ∑ b : V → B,
                f l r * g a * h b) =
              f l r * (∑ a : U → A, g a) *
                (∑ b : V → B, h b) := by
            calc
              _ = ∑ a : U → A,
                    (f l r * g a) * (∑ b : V → B, h b) := by
                      apply Finset.sum_congr rfl
                      intro a _
                      rw [Finset.mul_sum]
              _ = (∑ a : U → A, f l r * g a) *
                    (∑ b : V → B, h b) := by rw [Finset.sum_mul]
              _ = _ := by
                conv_rhs =>
                  arg 1
                  rw [Finset.mul_sum]
          calc
            (∑ l : U → L, ∑ a : U → A,
              ∑ r : V → R, ∑ b : V → B,
                f l r * g a * h b) =
              ∑ l : U → L, ∑ r : V → R,
                ∑ a : U → A, ∑ b : V → B,
                  f l r * g a * h b := by
                    apply Finset.sum_congr rfl
                    intro l _
                    rw [Finset.sum_comm]
            _ = ∑ l : U → L, ∑ r : V → R,
                  f l r * (∑ a : U → A, g a) *
                    (∑ b : V → B, h b) := by
                    simp_rw [inner]
            _ = _ := by simp only [← Finset.sum_mul]

namespace SymPlGH.TwoSorted

variable {K : Type*} [CommSemiring K]
variable {L R A B : Type*}
  [Fintype L] [Fintype R] [Fintype A] [Fintype B]

def GraphCode.leftEnd (g : GraphCode) (valid : g.Valid)
    (edge : Fin g.edges.length) : Fin g.leftVertices :=
  ⟨(g.edges.get edge).1, (valid edge).1⟩

def GraphCode.rightEnd (g : GraphCode) (valid : g.Valid)
    (edge : Fin g.edges.length) : Fin g.rightVertices :=
  ⟨(g.edges.get edge).2, (valid edge).2⟩

/-- The two-sorted value with one arbitrary local field at each vertex. -/
noncomputable def GraphCode.weightedBaseValue
    (g : GraphCode) (valid : g.Valid)
    (kernel : L → R → K)
    (leftField : Fin g.leftVertices → L → K)
    (rightField : Fin g.rightVertices → R → K) : K :=
  ∑ la : Fin g.leftVertices → L,
    ∑ ra : Fin g.rightVertices → R,
      (∏ edge : Fin g.edges.length,
        kernel (la (g.leftEnd valid edge))
          (ra (g.rightEnd valid edge))) *
      (∏ v : Fin g.leftVertices, leftField v (la v)) *
      (∏ v : Fin g.rightVertices, rightField v (ra v))

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted

variable {K : Type*} [Field K]
variable {L R : Type*} [Fintype L] [Fintype R]

end SymPlGH.TwoSorted
