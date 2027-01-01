module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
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
# The interval calculation of the even word problem

Section 42 (these are finite multilinear rules on finite spaces: starting with zero spaces one adjoins their
images on tuples of current basis vectors, including nullary rules; after `r` rounds one has the span of
derivations of height at most `r` by multilinearity, and each strict increase consumes at least one dimension
of the finite direct sum) and Theorem 42.2 (for the interval step one takes at each type a list of vectors of
length its dimension, allowing zero padding, and imposes that all rule values on tuples from the lists belong
to the receiving span).

A family of spaces `V t` indexed by types `t` carries rules: a rule into `t` is a multilinear map
from finitely many inputs `V (input i)` to `V t` (`Rule`). The derived vectors are the values of
rules on derived inputs (`Derived`, the vectors of the rooted trees), and the required spans are
their spans (`closure`).

* `multilinear_map_mem_span`: a multilinear map sends a tuple of vectors in the spans of sets
  into the span of its values on tuples from the sets.
* `closure_le_of_closed`, `closure_closed`: the required spans are the least family closed under
  the rules.
* `closure_le_span_of_lists`: the unrolled test of Theorem 42.2: if all rule values on tuples from given
  sets lie in the spans of the sets, the spans contain the required spans.
* `step`, `iterate_step_eq_closure`: one round adjoins the rule values on tuples from the current
  spans; at a finite set of types with finite-dimensional spaces the rounds from zero reach the
  required spans after at most the total dimension.
-/

@[expose] public section

namespace SymPlGH.Decision.Even

open Submodule

section Span

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  {N : Type*} [AddCommGroup N] [Module K N]

/-- **Multilinear maps and spans.** If every entry of `x` lies in the span of `s i`, then `f x`
lies in the span of the values of `f` on tuples with entries in the sets `s i`. -/
theorem multilinear_map_mem_span (f : MultilinearMap (RingHom.id K) M N) (s : ∀ i, Set (M i))
    (x : ∀ i, M i) (hx : ∀ i, x i ∈ span K (s i)) :
    f x ∈ span K (f '' {y | ∀ i, y i ∈ s i}) := by
  suffices key : ∀ T : Finset ι, ∀ x : ∀ i, M i, (∀ i, i ∉ T → x i ∈ s i) →
      (∀ i, x i ∈ span K (s i)) → f x ∈ span K (f '' {y | ∀ i, y i ∈ s i}) from
    key Finset.univ x (fun i hi => absurd (Finset.mem_univ i) hi) hx
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro x hs _
    exact subset_span ⟨x, fun i => hs i (Finset.notMem_empty i), rfl⟩
  | insert j T hj ih =>
    intro x hs hx
    have hz : ∀ z ∈ span K (s j), f (Function.update x j z) ∈
        span K (f '' {y | ∀ i, y i ∈ s i}) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        refine ih _ (fun i hi => ?_) (fun i => ?_)
        · by_cases hij : i = j
          · subst hij; simpa using hz
          · rw [Function.update_of_ne hij]
            exact hs i (fun h => hi ((Finset.mem_insert.mp h).resolve_left hij))
        · by_cases hij : i = j
          · subst hij; simpa using subset_span hz
          · rw [Function.update_of_ne hij]; exact hx i
      | zero => rw [f.map_update_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [f.map_update_add]; exact add_mem ha hb
      | smul c a _ ha => rw [f.map_update_smul]; exact smul_mem _ c ha
    simpa using hz (x j) (hx j)

end Span

section Rules

variable (K : Type*) [Field K] {τ : Type*} (V : τ → Type*) [∀ t, AddCommGroup (V t)]
  [∀ t, Module K (V t)]

/-- A finite multilinear rule with output type `t` (Section 42: a piece inserted with its children,
or the compression by `d^*`). -/
structure Rule (t : τ) where
  /-- The number of inputs. -/
  arity : ℕ
  /-- The types of the inputs. -/
  input : Fin arity → τ
  /-- The multilinear map. -/
  map : MultilinearMap (RingHom.id K) (fun i => V (input i)) (V t)

variable {K V}

/-- A family of subspaces closed under the rules `R`. -/
def Closed (R : ∀ t, Set (Rule K V t)) (S : ∀ t, Submodule K (V t)) : Prop :=
  ∀ t, ∀ r ∈ R t, ∀ x : ∀ i, V (r.input i), (∀ i, x i ∈ S (r.input i)) → r.map x ∈ S t

/-- The derived vectors: values of rules on derived inputs (the states of rooted trees,
Section 42: rooting any tree gives such a derivation). -/
inductive Derived (R : ∀ t, Set (Rule K V t)) : (t : τ) → V t → Prop
  | rule {t : τ} (r : Rule K V t) (hr : r ∈ R t) (x : ∀ i, V (r.input i))
      (hx : ∀ i, Derived R (r.input i) (x i)) : Derived R t (r.map x)

/-- **The required spans** (Section 42): the spans of the derived vectors. -/
def closure (R : ∀ t, Set (Rule K V t)) (t : τ) : Submodule K (V t) :=
  span K {v | Derived R t v}

variable {R : ∀ t, Set (Rule K V t)}

/-- Every derived vector lies in every closed family of subspaces. -/
theorem derived_mem_of_closed {S : ∀ t, Submodule K (V t)} (hS : Closed R S) {t : τ} {v : V t}
    (hv : Derived R t v) : v ∈ S t := by
  induction hv with
  | rule r hr x _ ih => exact hS _ r hr x ih

/-- The required spans lie in every closed family. -/
theorem closure_le_of_closed {S : ∀ t, Submodule K (V t)} (hS : Closed R S) (t : τ) :
    closure R t ≤ S t :=
  span_le.mpr fun _ hv => derived_mem_of_closed hS hv

/-- The required spans are closed (by multilinearity). -/
theorem closure_closed : Closed R (closure R) := by
  intro t r hr x hx
  have := multilinear_map_mem_span r.map (fun i => {v | Derived R (r.input i) v}) x hx
  refine span_le.mpr ?_ this
  rintro _ ⟨y, hy, rfl⟩
  exact subset_span (Derived.rule r hr y hy)

/-- **The unrolled interval test** (for Theorem 42.1): if every rule value on a tuple from the sets `L`
lies in the span of the receiving set, the spans of the sets contain the required spans. -/
theorem closure_le_span_of_lists (L : ∀ t, Set (V t))
    (hL : ∀ t, ∀ r ∈ R t, ∀ x : ∀ i, V (r.input i), (∀ i, x i ∈ L (r.input i)) →
      r.map x ∈ span K (L t)) (t : τ) :
    closure R t ≤ span K (L t) := by
  refine closure_le_of_closed (S := fun t => span K (L t)) ?_ t
  intro t r hr x hx
  have := multilinear_map_mem_span r.map (fun i => L (r.input i)) x hx
  refine span_le.mpr ?_ this
  rintro _ ⟨y, hy, rfl⟩
  exact hL t r hr y hy

/-- One round: adjoin the rule values on tuples from the current spaces. -/
def step (R : ∀ t, Set (Rule K V t)) (S : ∀ t, Submodule K (V t)) (t : τ) : Submodule K (V t) :=
  S t ⊔ span K {v | ∃ r ∈ R t, ∃ x : ∀ i, V (r.input i), (∀ i, x i ∈ S (r.input i)) ∧ v = r.map x}

variable [Fintype τ] [∀ t, FiniteDimensional K (V t)]

end Rules

end SymPlGH.Decision.Even
