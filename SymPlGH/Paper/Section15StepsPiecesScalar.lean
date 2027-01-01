module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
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
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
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
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.70: the scalar law

The algebra `𝒩` of the numberings is read in coordinates `X`: a product `m`, a unit `1` and an
involution `η ↦ η^*` for which the adjoint of a left multiplication is the left multiplication by
the adjoint (`NumberingAlgebra`). The realisable maps of `𝒩` to itself form a class closed under
composition and scalar multiples, and they satisfy the first form of (P): a positive semidefinite
realisable map is a nonnegative multiple of an orthogonal projection (`RealisableEndos`). A central
projection `v` is realisable when its multiplication is; `k` is minimal realisable when it is a
nonzero realisable central projection with no nonzero realisable central projection strictly below
it (`k' ≤ k` means `k' k = k'`).

`scalar_law`: **Lemma 15.70**: a positive semidefinite realisable map of `𝒩` to itself that commutes
with the two actions is the multiplication by a central element `x = λ v` with `λ ≥ 0` and `v` a
central projection, realisable when `x ≠ 0`; and for a minimal realisable central projection `k`
there is a number `ω_k(x) ≥ 0` with `x k = ω_k(x) k` and `x k' = ω_k(x) k'` for every central
projection `k' ≤ k`, realisable or not (15.scalar).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix ComplexOrder

/-- **An algebra in coordinates `X`** with product, unit and involution, the adjoint of every left
multiplication being the left multiplication by the adjoint. -/
structure NumberingAlgebra (X : Type) [Fintype X] [DecidableEq X] where
  mul : Matrix X (X × X) ℂ
  unit : X → ℂ
  star : (X → ℂ) → X → ℂ

namespace NumberingAlgebra

variable {X : Type} [Fintype X] [DecidableEq X] (N : NumberingAlgebra X)

/-- The product of two elements. -/
def nprod (a b : X → ℂ) : X → ℂ := fun i => ∑ p : X × X, N.mul i p * a p.1 * b p.2

/-- The left multiplication `l(a)`. -/
def nlmul (a : X → ℂ) : Matrix X X ℂ := Matrix.of fun i b => ∑ c, N.mul i (c, b) * a c

/-- The right multiplication `r(a)`. -/
def nrmul (a : X → ℂ) : Matrix X X ℂ := Matrix.of fun i c => ∑ b, N.mul i (c, b) * a b

theorem nlmul_mulVec (a b : X → ℂ) : N.nlmul a *ᵥ b = N.nprod a b := by
  funext i
  simp only [nlmul, nprod, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem nrmul_mulVec (a b : X → ℂ) : N.nrmul a *ᵥ b = N.nprod b a := by
  funext i
  simp only [nrmul, nprod, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem nprod_zero_left (b : X → ℂ) : N.nprod 0 b = 0 := by
  funext i; simp [nprod]

theorem nprod_smul_left (c : ℂ) (a b : X → ℂ) : N.nprod (c • a) b = c • N.nprod a b := by
  funext i
  simp only [nprod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem nprod_smul_right (c : ℂ) (a b : X → ℂ) : N.nprod a (c • b) = c • N.nprod a b := by
  funext i
  simp only [nprod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The laws**: associative and unital, and `l(a)^* = l(a^*)`. -/
structure Laws : Prop where
  assoc : ∀ a b c, N.nprod (N.nprod a b) c = N.nprod a (N.nprod b c)
  unit_nprod : ∀ a, N.nprod N.unit a = a
  nprod_unit : ∀ a, N.nprod a N.unit = a
  nlmul_adj : ∀ a, (N.nlmul a)ᴴ = N.nlmul (N.star a)

/-- A central element. -/
def IsCentralElem (x : X → ℂ) : Prop := ∀ a, N.nprod x a = N.nprod a x

/-- **A central projection**: central, idempotent and self-adjoint. -/
structure IsCentralProj (v : X → ℂ) : Prop where
  central : N.IsCentralElem v
  idem : N.nprod v v = v
  adj : N.star v = v

/-- `k' ≤ k` for central projections: `k' k = k'`. -/
def Le (k' k : X → ℂ) : Prop := N.nprod k' k = k'

/-- **The realisable maps of `𝒩` to itself**: closed under composition and scalar multiples, with
the first form of (P): a positive semidefinite realisable map is a nonnegative multiple of an
orthogonal projection. -/
structure RealisableEndos (Re : Matrix X X ℂ → Prop) : Prop where
  mul : ∀ A B, Re A → Re B → Re (A * B)
  smul : ∀ (c : ℂ) A, Re A → Re (c • A)
  principle : ∀ A, Re A → A.PosSemidef →
    ∃ (l : ℝ) (E : Matrix X X ℂ), 0 ≤ l ∧ E * E = E ∧ Eᴴ = E ∧ A = (l : ℂ) • E

/-- **A minimal realisable central projection**: nonzero, realisable, with no nonzero realisable
central projection strictly below it. -/
structure MinimalRealisable (Re : Matrix X X ℂ → Prop) (k : X → ℂ) : Prop where
  proj : N.IsCentralProj k
  ne_zero : k ≠ 0
  real : Re (N.nlmul k)
  minimal : ∀ k', N.IsCentralProj k' → Re (N.nlmul k') → N.Le k' k → k' = 0 ∨ k' = k

variable {N}

theorem nlmul_unit_mulVec (hN : N.Laws) (a : X → ℂ) : N.nlmul a *ᵥ N.unit = a := by
  rw [nlmul_mulVec, hN.nprod_unit]

theorem nlmul_injective (hN : N.Laws) {a b : X → ℂ} (h : N.nlmul a = N.nlmul b) : a = b := by
  rw [← nlmul_unit_mulVec hN a, ← nlmul_unit_mulVec hN b, h]

theorem matrix_ext_mulVec {A B : Matrix X X ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem nlmul_nprod (hN : N.Laws) (a b : X → ℂ) : N.nlmul (N.nprod a b) = N.nlmul a * N.nlmul b :=
  matrix_ext_mulVec fun c => by
    rw [← Matrix.mulVec_mulVec, nlmul_mulVec, nlmul_mulVec, nlmul_mulVec, hN.assoc]

theorem star_zero (hN : N.Laws) : N.star 0 = 0 := by
  apply nlmul_injective hN
  rw [← hN.nlmul_adj]
  have : N.nlmul 0 = 0 := by ext i j; simp [nlmul]
  rw [this, Matrix.conjTranspose_zero]

/-- A map that commutes with both multiplications is the multiplication by a central element. -/
theorem eq_nlmul_of_commute (hN : N.Laws) {M : Matrix X X ℂ}
    (hl : ∀ a, M * N.nlmul a = N.nlmul a * M) (hr : ∀ a, M * N.nrmul a = N.nrmul a * M) :
    M = N.nlmul (M *ᵥ N.unit) ∧ N.IsCentralElem (M *ᵥ N.unit) := by
  set x := M *ᵥ N.unit
  have h1 : ∀ b, M *ᵥ b = N.nprod x b := fun b => by
    have e : b = N.nrmul b *ᵥ N.unit := by rw [nrmul_mulVec, hN.unit_nprod]
    conv_lhs => rw [e]
    rw [Matrix.mulVec_mulVec, hr, ← Matrix.mulVec_mulVec, nrmul_mulVec]
  have h2 : ∀ b, M *ᵥ b = N.nprod b x := fun b => by
    have e : b = N.nlmul b *ᵥ N.unit := nlmul_unit_mulVec hN b |>.symm
    conv_lhs => rw [e]
    rw [Matrix.mulVec_mulVec, hl, ← Matrix.mulVec_mulVec, nlmul_mulVec]
  exact ⟨matrix_ext_mulVec fun b => by rw [h1, nlmul_mulVec], fun a => by rw [← h1, h2]⟩

theorem nprod_centralProj (hN : N.Laws) {v k : X → ℂ} (hv : N.IsCentralProj v) (hk : N.IsCentralProj k) :
    N.IsCentralProj (N.nprod v k) := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [hN.assoc, hk.central a, ← hN.assoc, hv.central a, hN.assoc]
  · calc N.nprod (N.nprod v k) (N.nprod v k) = N.nprod v (N.nprod (N.nprod k v) k) := by
          rw [hN.assoc, ← hN.assoc k]
      _ = N.nprod v (N.nprod (N.nprod v k) k) := by rw [hk.central v]
      _ = N.nprod (N.nprod v v) (N.nprod k k) := by rw [hN.assoc v k k, ← hN.assoc]
      _ = N.nprod v k := by rw [hv.idem, hk.idem]
  · apply nlmul_injective hN
    rw [← hN.nlmul_adj, nlmul_nprod hN, Matrix.conjTranspose_mul, hN.nlmul_adj, hN.nlmul_adj, hv.adj, hk.adj,
      ← nlmul_nprod hN, hk.central v, nlmul_nprod hN]

/-- **Lemma 15.70** (Step 7: the scalar law). -/
theorem scalar_law (hN : N.Laws) {Re : Matrix X X ℂ → Prop} (hRe : RealisableEndos Re)
    {k : X → ℂ} (hk : N.MinimalRealisable Re k)
    {M : Matrix X X ℂ} (hM : Re M) (hpos : M.PosSemidef)
    (hl : ∀ a, M * N.nlmul a = N.nlmul a * M) (hr : ∀ a, M * N.nrmul a = N.nrmul a * M) :
    ∃ x : X → ℂ, M = N.nlmul x ∧ N.IsCentralElem x ∧
      (∃ (l : ℝ) (v : X → ℂ), 0 ≤ l ∧ N.IsCentralProj v ∧ x = (l : ℂ) • v ∧ (x ≠ 0 → Re (N.nlmul v))) ∧
      ∃ ω : ℝ, 0 ≤ ω ∧ N.nprod x k = (ω : ℂ) • k ∧
        ∀ k', N.IsCentralProj k' → N.Le k' k → N.nprod x k' = (ω : ℂ) • k' := by
  obtain ⟨hMx, hcent⟩ := eq_nlmul_of_commute hN hl hr
  set x := M *ᵥ N.unit
  obtain ⟨l, E, hl0, hEE, hEa, hME⟩ := hRe.principle M hM hpos
  by_cases hlz : (l : ℂ) = 0
  · -- `x = 0`
    have hx : x = 0 := by
      change M *ᵥ N.unit = 0
      rw [hME, hlz, zero_smul, Matrix.zero_mulVec]
    refine ⟨x, hMx, hcent, ⟨0, 0, le_rfl, ⟨fun a => by rw [nprod_zero_left]; funext i; simp [nprod],
      nprod_zero_left N 0, star_zero hN⟩, by rw [hx]; simp, fun h => absurd hx h⟩, 0, le_rfl, ?_, ?_⟩
    · rw [hx, nprod_zero_left]; simp
    · intro k' _ _
      rw [hx, nprod_zero_left]; simp
  · set v := (l : ℂ)⁻¹ • x
    have hxv : x = (l : ℂ) • v := by rw [smul_smul, mul_inv_cancel₀ hlz, one_smul]
    have hlv : N.nlmul v = E := by
      have e : N.nlmul x = (l : ℂ) • N.nlmul v := by
        rw [hxv]; ext i j; simp [nlmul, Finset.mul_sum, mul_left_comm]
      have e2 : (l : ℂ) • E = (l : ℂ) • N.nlmul v := by rw [← hME, hMx, e]
      exact (smul_right_injective _ hlz e2).symm
    have hvE : v = E *ᵥ N.unit := by rw [← hlv, nlmul_unit_mulVec hN]
    have hvproj : N.IsCentralProj v := by
      refine ⟨fun a => ?_, ?_, ?_⟩
      · change N.nprod ((l : ℂ)⁻¹ • x) a = N.nprod a ((l : ℂ)⁻¹ • x)
        rw [nprod_smul_left, nprod_smul_right, hcent a]
      · rw [← nlmul_mulVec, hlv, hvE, Matrix.mulVec_mulVec, hEE]
      · apply nlmul_injective hN
        rw [← hN.nlmul_adj, hlv, hEa]
    have hvreal : Re (N.nlmul v) := by
      rw [hlv]
      have : E = (l : ℂ)⁻¹ • M := by rw [hME, smul_smul, inv_mul_cancel₀ hlz, one_smul]
      rw [this]
      exact hRe.smul _ M hM
    have hvk := nprod_centralProj hN hvproj hk.proj
    have hvkreal : Re (N.nlmul (N.nprod v k)) := by
      rw [nlmul_nprod hN]; exact hRe.mul _ _ hvreal hk.real
    have hvkle : N.Le (N.nprod v k) k := by
      change N.nprod (N.nprod v k) k = N.nprod v k
      rw [hN.assoc, hk.proj.idem]
    have key : ∀ k', N.Le k' k → N.nprod v k' = N.nprod k' (N.nprod v k) := by
      intro k' hk'
      calc N.nprod v k' = N.nprod v (N.nprod k' k) := by rw [hk']
        _ = N.nprod (N.nprod k' v) k := by rw [← hN.assoc, hvproj.central k']
        _ = N.nprod k' (N.nprod v k) := by rw [hN.assoc]
    refine ⟨x, hMx, hcent, ⟨l, v, hl0, hvproj, hxv, fun _ => hvreal⟩, ?_⟩
    rcases hk.minimal _ hvk hvkreal hvkle with h0 | h1
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · rw [hxv, nprod_smul_left, h0]; simp
      · intro k' _ hk'
        rw [hxv, nprod_smul_left, key k' hk', h0]
        have : N.nprod k' 0 = 0 := by funext i; simp [nprod]
        rw [this]; simp
    · refine ⟨l, hl0, ?_, ?_⟩
      · rw [hxv, nprod_smul_left, h1]
      · intro k' _ hk'
        rw [hxv, nprod_smul_left, key k' hk', h1, hk']

end NumberingAlgebra

end SymPlGH.Paper.Section15Steps
