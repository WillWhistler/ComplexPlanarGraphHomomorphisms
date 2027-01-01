module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Orthogonal projections on coordinate spaces commuting with adjointable maps

For a finite type `ι`, the complex functions on `ι` carry the Hermitian form
`herm x y = ∑ conj (x i) y i`. The orthogonal projection `projOnto B` onto a subspace `B` is the
orthogonal projection of `EuclideanSpace ℂ ι` transported to functions. If a linear map `T` and its
adjoint `T'` carry `B` into `B'` and `B'` into `B`, then `T` commutes with the projections
(`projOnto_comm`).

This is the step of the proof of Lemma 15.24 in which the orthogonal projection onto the
neutral states in each multidegree commutes with right multiplication by every `b_j` (that
multiplication and its adjoint are morphisms of the category and keep the state spaces).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperPoly

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The Hermitian form `∑ conj (x i) y i`. -/
def herm (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

/-- Swapping the arguments of the Hermitian pairing conjugates it. -/
theorem herm_swap (x y : ι → ℂ) : herm y x = star (herm x y) := by
  simp only [herm, star_sum, star_mul, star_star]

/-- The subspace of the Euclidean space corresponding to a subspace of functions. -/
def euclidSub (B : Submodule ℂ (ι → ℂ)) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  B.comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap

/-- The inner product on `ℓ²` agrees with the Hermitian pairing of the underlying vectors. -/
theorem inner_toLp (x y : ι → ℂ) :
    inner ℂ ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm x) ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm y) =
      herm x y := by
  show inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [herm, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The orthogonal projection** onto a subspace of functions, for the form `herm`. -/
def projOnto (B : Submodule ℂ (ι → ℂ)) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap ∘ₗ (euclidSub B).starProjection.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap

/-- The orthogonal projection onto a subspace lands in the subspace. -/
theorem projOnto_mem (B : Submodule ℂ (ι → ℂ)) (x : ι → ℂ) : projOnto B x ∈ B :=
  (euclidSub B).starProjection_apply_mem _

/-- The orthogonal projection fixes the vectors of the subspace. -/
theorem projOnto_eq_self {B : Submodule ℂ (ι → ℂ)} {x : ι → ℂ} (hx : x ∈ B) : projOnto B x = x := by
  have : (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm x ∈ euclidSub B := by
    show (WithLp.linearEquiv 2 ℂ (ι → ℂ)) ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm x) ∈ B
    simpa using hx
  simp only [projOnto, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
    Function.comp_apply]
  rw [(euclidSub B).starProjection_eq_self_iff.mpr this]
  simp

/-- `x - projOnto B x` is orthogonal to `B`. -/
theorem herm_sub_projOnto (B : Submodule ℂ (ι → ℂ)) (x : ι → ℂ) {b : ι → ℂ} (hb : b ∈ B) :
    herm b (x - projOnto B x) = 0 := by
  have hmem := (euclidSub B).sub_starProjection_mem_orthogonal
    ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm x)
  have hb' : (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm b ∈ euclidSub B := by
    show (WithLp.linearEquiv 2 ℂ (ι → ℂ)) ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm b) ∈ B
    simpa using hb
  have h := (Submodule.mem_orthogonal _ _).mp hmem _ hb'
  rw [← inner_toLp]
  convert h using 2
  simp [projOnto]

/-- **Orthogonal projections commute with a map whose adjoint keeps the subspaces.** -/
theorem projOnto_comm {B : Submodule ℂ (ι → ℂ)} {B' : Submodule ℂ (κ → ℂ)}
    (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (T' : (κ → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hadj : ∀ x y, herm (T x) y = herm x (T' y)) (hT : ∀ x ∈ B, T x ∈ B')
    (hT' : ∀ y ∈ B', T' y ∈ B) (x : ι → ℂ) : projOnto B' (T x) = T (projOnto B x) := by
  have hv : (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm (T (projOnto B x)) ∈ euclidSub B' := by
    show (WithLp.linearEquiv 2 ℂ (κ → ℂ)) ((WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm _) ∈ B'
    simpa using hT _ (projOnto_mem B x)
  have hvo : (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm (T x) -
      (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm (T (projOnto B x)) ∈ (euclidSub B')ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw' : (WithLp.linearEquiv 2 ℂ (κ → ℂ)) w ∈ B' := hw
    rw [← map_sub, ← map_sub]
    obtain ⟨y, rfl⟩ := (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm.surjective w
    rw [inner_toLp, herm_swap]
    simp only [LinearEquiv.apply_symm_apply] at hw'
    rw [hadj, ← herm_swap, herm_sub_projOnto B x (hT' y hw')]
  have := (euclidSub B').eq_starProjection_of_mem_orthogonal hv hvo
  simp only [projOnto, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
    Function.comp_apply]
  rw [this]
  rfl

end SymPlGH.Algebra.SuperPoly
