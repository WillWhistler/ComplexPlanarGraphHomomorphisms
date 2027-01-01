module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.ContinuousMap.Ideals
public import Mathlib.Topology.ContinuousMap.Star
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
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.WithTopology

/-!
# The unit algebra at a finite orbit

Restriction on a finite orbit of the unit spectrum is onto its full
function algebra. The kernel is a closed invariant ideal. Constants
evaluate to their original values in each point summand.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open MulAction
open scoped Classical

variable {A Y : Type*} [Group A] [MulAction A Y] [TopologicalSpace Y]

/-- The functions on the unit spectrum vanishing along the selected orbit. -/
noncomputable def orbitIdeal (A : Type*) [Group A] [MulAction A Y] (y : Y) : Ideal C(Y, ℂ) :=
  ContinuousMap.idealOfSet ℂ (orbit A y)ᶜ

/-- A function lies in the orbit ideal exactly when it vanishes on the orbit. -/
theorem mem_orbitIdeal_iff {y : Y} {f : C(Y, ℂ)} :
    f ∈ orbitIdeal A y ↔ ∀ x : orbit A y, f x = 0 := by
  simp only [orbitIdeal, ContinuousMap.mem_idealOfSet, compl_compl]
  exact ⟨fun h x => h x.property, fun h x hx => h ⟨x, hx⟩⟩

/-- The orbit ideal is closed. -/
theorem isClosed_orbitIdeal (y : Y) : IsClosed (orbitIdeal A y : Set C(Y, ℂ)) :=
  ContinuousMap.idealOfSet_closed ℂ _

/-- The orbit ideal is closed under conjugation. -/
theorem orbitIdeal_star_closed (y : Y) {f : C(Y, ℂ)} (hf : f ∈ orbitIdeal A y) :
    star f ∈ orbitIdeal A y := by
  rw [mem_orbitIdeal_iff] at hf ⊢
  intro x
  change star (f x) = 0
  rw [hf x, star_zero]

/-- A scalar transported by the action still vanishes in the chosen orbit. -/
theorem orbitIdeal_invariant (y : Y) (a : A) (g : C(Y, Y))
    (hg : ∀ x, g x = a • x) {f : C(Y, ℂ)} (hf : f ∈ orbitIdeal A y) :
    f.comp g ∈ orbitIdeal A y := by
  rw [mem_orbitIdeal_iff] at hf ⊢
  rintro ⟨x, hx⟩
  rcases hx with ⟨b, rfl⟩
  change f (g (b • y)) = 0
  rw [hg, ← mul_smul]
  exact hf ⟨(a * b) • y, ⟨a * b, rfl⟩⟩

/-- Evaluation of unit functions at all points of the chosen orbit. -/
noncomputable def orbitRestriction (A : Type*) [Group A] [MulAction A Y] (y : Y) :
    C(Y, ℂ) →ₐ[ℂ] (orbit A y → ℂ) :=
  AlgHom.pi fun x => ContinuousMap.evalAlgHom ℂ ℂ x.val

/-- Restriction to an orbit evaluates on the orbit. -/
@[simp]
theorem orbitRestriction_apply (y : Y) (f : C(Y, ℂ)) (x : orbit A y) :
    orbitRestriction A y f x = f x := rfl

/-- The kernel of restriction to an orbit is the orbit ideal. -/
theorem orbitRestriction_ker (y : Y) :
    RingHom.ker (orbitRestriction A y : C(Y, ℂ) →+* (orbit A y → ℂ)) = orbitIdeal A y := by
  ext f
  rw [mem_orbitIdeal_iff, RingHom.mem_ker]
  exact ⟨fun h x => congrFun h x, fun h => funext h⟩

section Finite

variable [Finite A]

omit [TopologicalSpace Y] in
/-- Orbits are finite. -/
theorem finite_orbit (y : Y) : (orbit A y).Finite := Set.finite_range _

variable [T1Space Y] [NormalSpace Y]

/-- Prescribed values on the finite orbit extend to a continuous function. -/
theorem orbitRestriction_surjective (y : Y) : Function.Surjective (orbitRestriction A y) := by
  let := (finite_orbit (A := A) y).fintype
  have delta : ∀ x : orbit A y, ∃ f : C(Y, ℂ), ∀ z : orbit A y, f z = if z = x then 1 else 0 := by
    intro x
    have h₀ : IsClosed (orbit A y \ {x.val}) := ((finite_orbit (A := A) y).subset Set.sdiff_subset).isClosed
    obtain ⟨f, hf₀, hf₁, _⟩ := exists_continuous_zero_one_of_isClosed h₀ (isClosed_singleton (x := x.val))
      (Set.disjoint_sdiff_left)
    refine ⟨⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩, ?_⟩
    intro z
    by_cases h : z = x
    · subst z
      simpa using congrArg Complex.ofReal (hf₁ (Set.mem_singleton x.val))
    · have hz : z.val ∈ orbit A y \ {x.val} := ⟨z.property, fun hz => h (Subtype.ext hz)⟩
      simpa [h] using congrArg Complex.ofReal (hf₀ hz)
  choose f hf using delta
  intro g
  refine ⟨∑ x : orbit A y, g x • f x, ?_⟩
  ext x
  simp [hf, mul_ite]

/-- The scalar quotient has a coordinate for every point of the orbit. -/
noncomputable def orbitQuotient (y : Y) :
    (C(Y, ℂ) ⧸ orbitIdeal A y) ≃ₐ[ℂ] (orbit A y → ℂ) :=
  (Ideal.quotientEquivAlgOfEq ℂ (orbitRestriction_ker (A := A) y).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (orbitRestriction_surjective (A := A) y))

/-- The class of `f` in the orbit quotient, evaluated at a point `x` of the orbit, is `f x`. -/
@[simp]
theorem orbitQuotient_mk (y : Y) (f : C(Y, ℂ)) (x : orbit A y) :
    orbitQuotient (A := A) y (Ideal.Quotient.mk _ f) x = f x := by
  rfl

/-- Scalar preservation in every point summand of the unit quotient. -/
@[simp]
theorem orbitQuotient_scalar (y : Y) (z : ℂ) (x : orbit A y) :
    orbitQuotient (A := A) y (Ideal.Quotient.mk _ (ContinuousMap.const Y z)) x = z :=
  orbitQuotient_mk y _ x

end Finite

end SymPlGH.CompactOpening
