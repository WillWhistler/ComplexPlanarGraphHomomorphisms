module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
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
# One interval of stability among finitely many

Section 44: the sum of the ranks over all pairs is at most `r`, so for some `m = m_a`, `0 ≤ a ≤ r`, every
projection at `m` equals that at `L + 2m`, since there are `r + 1` successive intervals and the projections
increase. For finitely many increasing families of subspaces of finite-dimensional spaces of total dimension
`r` and the sequence `m_0`, `m_{a+1} = g(m_a)` with `g(m) ≥ m`, some `a ≤ r` has every family equal at `m_a`
and `g(m_a)` (`exists_stable`).
-/

@[expose] public section

namespace SymPlGH.Decision.Bounded

/-- The sequence `m_0`, `m_{a+1} = g(m_a)`. -/
def mseq (g : ℕ → ℕ) (m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | a + 1 => g (mseq g m₀ a)

/-- The next term of the sequence `mseq g m₀` is `g` applied to the current term. -/
theorem mseq_succ (g : ℕ → ℕ) (m₀ a : ℕ) : mseq g m₀ (a + 1) = g (mseq g m₀ a) := rfl

/-- If `g` is inflationary, the sequence `mseq g m₀` is monotone. -/
theorem mseq_mono (g : ℕ → ℕ) (hg : ∀ m, m ≤ g m) (m₀ : ℕ) : Monotone (mseq g m₀) :=
  monotone_nat_of_le_succ fun _ => hg _

/-- **Some interval among the first `r + 1` is stable** (Theorem 43.9). -/
theorem exists_stable {T : Type*} [Fintype T] {V : T → Type*} [∀ t, AddCommGroup (V t)]
    [∀ t, Module ℂ (V t)] [∀ t, FiniteDimensional ℂ (V t)] (J : ∀ t, ℕ → Submodule ℂ (V t))
    (hmono : ∀ t, Monotone (J t)) (g : ℕ → ℕ) (hg : ∀ m, m ≤ g m) (m₀ : ℕ) :
    ∃ a ≤ ∑ t, Module.finrank ℂ (V t), ∀ t, J t (g (mseq g m₀ a)) = J t (mseq g m₀ a) := by
  classical
  set r := ∑ t, Module.finrank ℂ (V t)
  let Dm : ℕ → ℕ := fun a => ∑ t, Module.finrank ℂ (J t (mseq g m₀ a))
  have hle : ∀ a t, J t (mseq g m₀ a) ≤ J t (g (mseq g m₀ a)) := fun a t => hmono t (hg _)
  have hD : ∀ a, Dm a ≤ r := fun a => Finset.sum_le_sum fun t _ => Submodule.finrank_le _
  by_contra hno
  push Not at hno
  have grow : ∀ a ≤ r + 1, a ≤ Dm a := by
    intro a
    induction a with
    | zero => intro _; exact Nat.zero_le _
    | succ a ih =>
      intro ha
      obtain ⟨t, ht⟩ := hno a (by omega)
      have hlt : J t (mseq g m₀ a) < J t (g (mseq g m₀ a)) := lt_of_le_of_ne (hle a t) (Ne.symm ht)
      have hstep : Dm a < Dm (a + 1) := by
        show ∑ t, Module.finrank ℂ (J t (mseq g m₀ a)) < ∑ t, Module.finrank ℂ (J t (g (mseq g m₀ a)))
        exact Finset.sum_lt_sum (fun t' _ => Submodule.finrank_mono (hle a t'))
          ⟨t, Finset.mem_univ _, Submodule.finrank_lt_finrank_of_lt hlt⟩
      have := ih (by omega)
      omega
  have := grow (r + 1) le_rfl
  have := hD (r + 1)
  omega

end SymPlGH.Decision.Bounded
