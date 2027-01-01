module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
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
public import Mathlib.Algebra.Group.Units.Opposite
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
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# The idempotent of a character of a reduced finite-dimensional commutative algebra

Section 15 (the endomorphisms of the unit in the linear verification category form a finite-dimensional
commutative `*`-algebra of central elements, and Theorem 13.32 applies on each of its simple components), the simple
unit component `e` containing the block `α`.

A reduced commutative finite-dimensional algebra `A` over a field `K` is a finite product of fields.
A character `χ : A → K` selects one factor: its idempotent `e` satisfies `χ(e) = 1` and
`e a = χ(a) e` for every `a`, so `e A = K e` (`exists_idempotent_of_character`). For a commutative
subalgebra of square matrices without nonzero square-zero elements the same holds
(`Matrix.exists_idempotent_of_character`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra

/-- **The idempotent of a character** of a reduced commutative finite-dimensional algebra: an
idempotent `e` with `χ(e) = 1` and `e a = χ(a) e` for every `a`. -/
theorem exists_idempotent_of_character {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [IsReduced A] (χ : A →ₐ[K] K) :
    ∃ e : A, e * e = e ∧ χ e = 1 ∧ ∀ a, e * a = χ a • e := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  obtain ⟨f, hf, hker⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker χ.toRingHom)
  have hfker : f ∈ RingHom.ker χ.toRingHom := by rw [hker]; exact Ideal.subset_span rfl
  have hχf : χ f = 0 := hfker
  refine ⟨1 - f, ?_, ?_, ?_⟩
  · have : f * f = f := hf
    rw [sub_mul, one_mul, mul_sub, mul_one, this, sub_self, sub_zero]
  · rw [map_sub, map_one, hχf, sub_zero]
  · intro a
    have hmem : a - algebraMap K A (χ a) ∈ RingHom.ker χ.toRingHom := by
      change χ (a - algebraMap K A (χ a)) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rw [hker, Ideal.mem_span_singleton'] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hz : (1 - f) * (a - algebraMap K A (χ a)) = 0 := by
      have : f * f = f := hf
      rw [← hc, mul_comm c, ← mul_assoc, sub_mul, one_mul, this, sub_self, zero_mul]
    rw [mul_sub, sub_eq_zero] at hz
    rw [hz, Algebra.smul_def, mul_comm]

/-- A ring without nonzero square-zero elements is reduced. -/
theorem isReduced_of_sq_eq_zero {A : Type*} [Ring A] (h : ∀ x : A, x * x = 0 → x = 0) :
    IsReduced A := by
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · rcases n with _ | _ | n
      · rw [pow_zero] at hn
        exact (subsingleton_of_zero_eq_one hn.symm).elim _ _
      · simpa using hn
      · omega
    · have h1 : x ^ (n - 1) * x ^ (n - 1) = 0 := by
        rw [← pow_add]
        have : n - 1 + (n - 1) = n + (n - 2) := by omega
        rw [this, pow_add, hn, zero_mul]
      exact ih (n - 1) (by omega) (h _ h1)

/-- **The idempotent of a character of a commutative matrix algebra**: for a subalgebra `S` of
square matrices over a field, commutative and without nonzero square-zero elements, and an
algebra map `χ : S → K`, there is an idempotent `E ∈ S` with `χ(E) = 1` and `E M = χ(M) E` for
every `M ∈ S`. -/
theorem Matrix.exists_idempotent_of_character {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (S : Subalgebra K (Matrix n n K)) (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hsq : ∀ x ∈ S, x * x = 0 → x = 0) (χ : S →ₐ[K] K) :
    ∃ E : S, E * E = E ∧ χ E = 1 ∧ ∀ M : S, E * M = χ M • E := by
  let cr : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := fun x y => Subtype.ext (hcomm x.1 x.2 y.1 y.2) }
  let _ : Algebra K S := S.algebra
  have : IsReduced S := isReduced_of_sq_eq_zero fun x hx =>
    Subtype.ext (hsq x.1 x.2 (congrArg Subtype.val hx))
  have : FiniteDimensional K S :=
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule S)
  exact SymPlGH.Algebra.exists_idempotent_of_character (A := S) χ

end SymPlGH.Algebra
