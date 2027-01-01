module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Multilinear.Basic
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
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
public import Mathlib.RingTheory.Polynomial.Pochhammer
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
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Averages of orthogonal projections: limit and stacking interpolation

Section 28, the abstract part. `Φ` of Section 28 is the average
of the `q` pinchings `X ↦ ∑_d L_cd X L_cd`, each a Hilbert–Schmidt
orthogonal projection. This file proves, for an average `T` of finitely
many orthogonal projections `P c` on a finite-dimensional complex inner
product space:

* `ProjectionAverage.re_inner_op`, `..._le`: the spectrum lies in `[0,1]`
  (an average of orthogonal projections for the Hilbert–Schmidt product);
* `ProjectionAverage.fixed_iff`: `T x = x` iff every `P c x = x` (if the
  norm pairing equals the squared norm, it does so for each orthogonal
  projection);
* `ProjectionAverage.tendsto_pow`: `T^j x → Π x` with `Π` the spectral
  projection at the eigenvalue one ("The limit `Π = lim_j Φ^j` projects
  orthogonally onto the fixed space"), `proj_fixed`, `proj_of_fixed`;
* `ProjectionAverage.mem_of_closed`: a closed set containing every
  `T^j x`, `j ≥ 1`, contains `Π x` (a limit of these powers; the Zariski closed sets are Euclidean
  closed);
* `ProjectionAverage.stacking`: the exact stacking interpolation. For
  `M` insertions there are fixed coefficients `γ` (depending on the
  spectrum and `M` only) with `F(Π x_1, …, Π x_M) = ∑_j γ_j
  F(T^{j+1} x_1, …, T^{j+1} x_M)` for every multilinear `F`. The number
  of powers used is the number of distinct nonzero products of `M`
  eigenvalues (`top_interpolation`, a Lagrange interpolation at the
  distinct nonzero products, which recovers the coefficient at `1`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open scoped InnerProductSpace BigOperators
open Finset

section Interpolation

/-- A product of numbers in `[0,1]` is one exactly when every factor is
one. -/
theorem prod_eq_one_iff_of_unit_interval {M : ℕ} (a : Fin M → ℝ)
    (h : ∀ k, 0 ≤ a k ∧ a k ≤ 1) : ∏ k, a k = 1 ↔ ∀ k, a k = 1 := by
  constructor
  · intro hp k
    by_contra hk
    have hlt : a k < 1 := lt_of_le_of_ne (h k).2 hk
    have hle : ∏ i ∈ univ.erase k, a i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)
    have hnn : 0 ≤ ∏ i ∈ univ.erase k, a i := Finset.prod_nonneg fun i _ => (h i).1
    rw [← Finset.mul_prod_erase _ _ (mem_univ k)] at hp
    nlinarith [(h k).1]
  · intro hk
    exact Finset.prod_eq_one fun k _ => hk k

/-- **Exact stacking interpolation, scalar form** (Section 28). For
numbers `μ_i ∈ [0,1]` and `M` slots there are coefficients `γ_j` such
that for every coefficient family `f` the sum of `f τ` over the
assignments using only eigenvalue one equals the combination of the
power sums `∑_τ f τ ∏_k μ_{τ k}^{j+1}`. -/
theorem top_interpolation {s M : ℕ} (μ : Fin s → ℝ) (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1) :
    ∃ (N : ℕ) (γ : Fin N → ℂ), ∀ f : (Fin M → Fin s) → ℂ,
      ∑ τ, (if ∀ k, μ (τ k) = 1 then f τ else 0) =
        ∑ j : Fin N, γ j * ∑ τ, f τ * ((∏ k, μ (τ k) : ℝ) : ℂ) ^ (j.val + 1) := by
  classical
  -- the distinct nonzero products
  let B : Finset ℂ := (univ.image fun τ : Fin M → Fin s => ((∏ k, μ (τ k) : ℝ) : ℂ)).erase 0
  let p : Polynomial ℂ := Lagrange.interpolate B id (fun b => if b = 1 then 1 else 0)
  have hinj : Set.InjOn (id : ℂ → ℂ) B := fun _ _ _ _ h => h
  have hdeg : p.degree < B.card := Lagrange.degree_interpolate_lt _ hinj
  refine ⟨B.card + 1, fun j => p.coeff j, fun f => ?_⟩
  have key : ∀ b ∈ (univ.image fun τ : Fin M → Fin s => ((∏ k, μ (τ k) : ℝ) : ℂ)),
      ∑ j : Fin (B.card + 1), p.coeff j * b ^ (j.val + 1) = if b = 1 then 1 else 0 := by
    intro b hb
    have hsum : ∑ j : Fin (B.card + 1), p.coeff j * b ^ (j.val + 1) = b * p.eval b := by
      rw [Polynomial.eval_eq_sum_range' (n := B.card + 1)]
      · rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => b * (p.coeff j * b ^ j))]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · by_cases hp : p = 0
        · rw [hp, Polynomial.natDegree_zero]; omega
        · have := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr hdeg
          omega
    rw [hsum]
    by_cases hb0 : b = 0
    · subst hb0
      simp
    · have hbB : b ∈ B := Finset.mem_erase.mpr ⟨hb0, hb⟩
      have := Lagrange.eval_interpolate_at_node (r := fun b => if b = 1 then (1 : ℂ) else 0) hinj hbB
      simp only [id] at this
      rw [this]
      split_ifs with h1
      · subst h1; simp
      · simp
  calc ∑ τ, (if ∀ k, μ (τ k) = 1 then f τ else 0)
      = ∑ τ, f τ * ∑ j : Fin (B.card + 1), p.coeff j * ((∏ k, μ (τ k) : ℝ) : ℂ) ^ (j.val + 1) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [key _ (Finset.mem_image_of_mem _ (mem_univ τ))]
        have e : ((∏ k, μ (τ k) : ℝ) : ℂ) = 1 ↔ ∀ k, μ (τ k) = 1 := by
          rw [← prod_eq_one_iff_of_unit_interval (fun k => μ (τ k)) (fun k => hμ (τ k))]
          exact_mod_cast Iff.rfl
        by_cases h : ∀ k, μ (τ k) = 1
        · rw [e.mpr h]
          simp only [h, implies_true, ↓reduceIte, mul_one]
        · have h' : ¬ ((∏ k, μ (τ k) : ℝ) : ℂ) = 1 := fun h' => h (e.mp h')
          simp only [h, h', ↓reduceIte, mul_zero]
    _ = ∑ j : Fin (B.card + 1), p.coeff j * ∑ τ, f τ * ((∏ k, μ (τ k) : ℝ) : ℂ) ^ (j.val + 1) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
        ring

end Interpolation


section Average

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An average of finitely many orthogonal projections (Section 28: `Φ` is
the average over `c` of the pinchings in the ratio bases `w_{c·}`). -/
structure ProjectionAverage (C : Type*) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  /-- The orthogonal projections. -/
  P : C → E →ₗ[ℂ] E
  symm : ∀ c, (P c).IsSymmetric
  idem : ∀ c x, P c (P c x) = P c x

namespace ProjectionAverage

variable {C : Type*} [Fintype C] (A : ProjectionAverage C E)

/-- The average `T = |C|⁻¹ ∑_c P c`. -/
def op : E →ₗ[ℂ] E := ((Fintype.card C : ℂ)⁻¹) • ∑ c, A.P c

/-- The averaged operator is the mean of the projections. -/
theorem op_apply (x : E) : A.op x = ((Fintype.card C : ℂ)⁻¹) • ∑ c, A.P c x := by
  simp [op, LinearMap.sum_apply]

/-- Each projection satisfies `⟨x, P x⟩ = ‖P x‖²`. -/
theorem inner_P_self (c : C) (x : E) : ⟪x, A.P c x⟫_ℂ = ⟪A.P c x, A.P c x⟫_ℂ := by
  calc ⟪x, A.P c x⟫_ℂ = ⟪x, A.P c (A.P c x)⟫_ℂ := by rw [A.idem]
    _ = ⟪A.P c x, A.P c x⟫_ℂ := (A.symm c x (A.P c x)).symm

/-- Each projection is orthogonal to its complement. -/
theorem inner_P_sub (c : C) (x : E) : ⟪A.P c x, x - A.P c x⟫_ℂ = 0 := by
  rw [inner_sub_right, A.symm c x x, A.inner_P_self, sub_self]

/-- Pythagoras for each projection. -/
theorem norm_sq_P_add (c : C) (x : E) : ‖x‖ ^ 2 = ‖A.P c x‖ ^ 2 + ‖x - A.P c x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (A.inner_P_sub c x)
  rw [add_sub_cancel] at h
  nlinarith [h]

/-- Each projection does not increase norms. -/
theorem norm_P_le (c : C) (x : E) : ‖A.P c x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [A.norm_sq_P_add c x]; nlinarith [sq_nonneg ‖x - A.P c x‖]

/-- The averaged operator is symmetric. -/
theorem op_isSymmetric : A.op.IsSymmetric := by
  unfold op
  exact (LinearMap.isSymmetric_sum univ fun c _ => A.symm c).smul (by simp)

/-- The quadratic form of the average is the average of the squared
norms of the projections. -/
theorem re_inner_op (x : E) :
    RCLike.re ⟪x, A.op x⟫_ℂ = (Fintype.card C : ℝ)⁻¹ * ∑ c, ‖A.P c x‖ ^ 2 := by
  rw [op_apply, inner_smul_right, inner_sum]
  simp_rw [A.inner_P_self]
  have e : ∀ c, ⟪A.P c x, A.P c x⟫_ℂ = ((‖A.P c x‖ ^ 2 : ℝ) : ℂ) := fun c => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp_rw [e]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

/-- The averaged operator is positive. -/
theorem re_inner_op_nonneg (x : E) : 0 ≤ RCLike.re ⟪x, A.op x⟫_ℂ := by
  rw [re_inner_op]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => sq_nonneg _)

variable [FiniteDimensional ℂ E]

/-- The spectral data of the average. -/
abbrev basis := A.op_isSymmetric.eigenvectorBasis (rfl : Module.finrank ℂ E = Module.finrank ℂ E)

/-- The eigenvalues of the average. -/
abbrev eig := A.op_isSymmetric.eigenvalues (rfl : Module.finrank ℂ E = Module.finrank ℂ E)

/-- The eigenbasis diagonalizes the averaged operator. -/
theorem op_basis (i : Fin (Module.finrank ℂ E)) : A.op (A.basis i) = (A.eig i : ℂ) • A.basis i :=
  A.op_isSymmetric.apply_eigenvectorBasis _ i

/-- The powers of the averaged operator act diagonally on the eigenbasis. -/
theorem op_pow_apply (j : ℕ) (x : E) :
    (A.op ^ j) x = ∑ i, ((A.eig i : ℂ) ^ j * ⟪A.basis i, x⟫_ℂ) • A.basis i := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mul, Module.End.one_apply]
    exact ((A.basis).sum_repr' x).symm
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, op_basis, smul_smul]
    ring_nf

/-- **The limit projection** `Π` (Section 28): the spectral projection at
the eigenvalue one. -/
def proj : E →ₗ[ℂ] E where
  toFun x := ∑ i, (if A.eig i = 1 then ⟪A.basis i, x⟫_ℂ else 0) • A.basis i
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [inner_add_right, add_smul]
  map_smul' c x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [inner_smul_right, smul_smul]

/-- The projection onto the fixed space is the sum over the eigenvalue-one basis vectors. -/
theorem proj_apply (x : E) :
    A.proj x = ∑ i, (if A.eig i = 1 then ⟪A.basis i, x⟫_ℂ else 0) • A.basis i := rfl

omit [Fintype C] in
/-- A nonempty finite type has positive cardinality. -/
theorem card_pos (C : Type*) [Fintype C] [Nonempty C] : (0 : ℝ) < Fintype.card C := by
  exact_mod_cast Fintype.card_pos

variable [Nonempty C]

/-- The averaged operator is a contraction. -/
theorem re_inner_op_le (x : E) : RCLike.re ⟪x, A.op x⟫_ℂ ≤ ‖x‖ ^ 2 := by
  rw [re_inner_op]
  have hc := card_pos C
  have : ∑ c, ‖A.P c x‖ ^ 2 ≤ ∑ _c : C, ‖x‖ ^ 2 := Finset.sum_le_sum fun c _ => A.norm_P_le c x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rw [inv_mul_le_iff₀ hc]
  exact this

/-- **The fixed space** (Lemma 28.3): `T x = x` exactly when every
projection fixes `x`. -/
theorem fixed_iff (x : E) : A.op x = x ↔ ∀ c, A.P c x = x := by
  constructor
  · intro hx c
    have hc := card_pos C
    have h1 : RCLike.re ⟪x, A.op x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [hx, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    rw [re_inner_op] at h1
    have hsum : ∑ c, (‖x‖ ^ 2 - ‖A.P c x‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp at h1
      linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      sub_nonneg.mpr (A.norm_P_le c x)).mp hsum c (mem_univ c)
    have hd : ‖x - A.P c x‖ ^ 2 = 0 := by
      have := A.norm_sq_P_add c x; linarith
    have : x - A.P c x = 0 := by
      rw [sq_eq_zero_iff, norm_eq_zero] at hd; exact hd
    exact (sub_eq_zero.mp this).symm
  · intro h
    rw [op_apply]
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := C)).ne'), one_smul]

/-- Every eigenvalue of the averaged operator lies in `[0, 1]`. -/
theorem eig_mem (i : Fin (Module.finrank ℂ E)) : 0 ≤ A.eig i ∧ A.eig i ≤ 1 := by
  have hb : ‖A.basis i‖ = 1 := (A.basis).orthonormal.1 i
  have e : RCLike.re ⟪A.basis i, A.op (A.basis i)⟫_ℂ = A.eig i := by
    rw [op_basis, inner_smul_right, inner_self_eq_norm_sq_to_K, hb]; simp
  constructor
  · rw [← e]; exact A.re_inner_op_nonneg _
  · rw [← e]; have := A.re_inner_op_le (A.basis i); rw [hb] at this; simpa using this

/-- The powers of each eigenvalue tend to one at eigenvalue one and to zero otherwise. -/
theorem tendsto_eig_pow (i : Fin (Module.finrank ℂ E)) :
    Filter.Tendsto (fun j : ℕ => (A.eig i : ℂ) ^ j) Filter.atTop
      (nhds (if A.eig i = 1 then 1 else 0)) := by
  obtain ⟨h0, h1⟩ := A.eig_mem i
  split_ifs with h
  · simp [h]
  · have hlt : A.eig i < 1 := lt_of_le_of_ne h1 h
    have := tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt
    have := (Complex.continuous_ofReal.tendsto 0).comp this
    simpa [Function.comp_def] using this

/-- **`Φ^j → Π`** (Section 28). -/
theorem tendsto_pow (x : E) :
    Filter.Tendsto (fun j : ℕ => (A.op ^ j) x) Filter.atTop (nhds (A.proj x)) := by
  simp_rw [op_pow_apply, proj_apply]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine Filter.Tendsto.smul_const ?_ _
  have := (A.tendsto_eig_pow i).mul_const ⟪A.basis i, x⟫_ℂ
  convert this using 2
  split_ifs <;> simp

/-- The averaged operator fixes the image of the fixed-space projection. -/
theorem op_proj (x : E) : A.op (A.proj x) = A.proj x := by
  rw [proj_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, op_basis, smul_smul]
  split_ifs with h
  · rw [h]; simp
  · simp

/-- `Π x` lies in the fixed space: every projection fixes it. -/
theorem p_proj (c : C) (x : E) : A.P c (A.proj x) = A.proj x :=
  (A.fixed_iff _).mp (A.op_proj x) c
/-- `Π` is the identity on the fixed space. -/
theorem proj_of_fixed {x : E} (hx : A.op x = x) : A.proj x = x := by
  have hpow : ∀ j, (A.op ^ j) x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hx]
  have := A.tendsto_pow x
  simp_rw [hpow] at this
  exact (tendsto_nhds_unique tendsto_const_nhds this).symm

/-- The fixed-space projection is idempotent. -/
theorem proj_proj (x : E) : A.proj (A.proj x) = A.proj x := A.proj_of_fixed (A.op_proj x)


/-- **Exact stacking interpolation** (Section 28). For `M` insertion slots
there are coefficients `γ_0, …, γ_{N-1}`, depending only on the
spectrum of `T` and on `M`, such that for every multilinear functional
`F` (the value of a closed instance as a function of its `M`
occurrences) and all inputs `x_k`,
`F(Π x_1, …, Π x_M) = ∑_j γ_j F(T^{j+1} x_1, …, T^{j+1} x_M)`. -/
theorem stacking (M : ℕ) :
    ∃ (N : ℕ) (γ : Fin N → ℂ), ∀ (F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin M => E) ℂ) (x : Fin M → E),
      F (fun k => A.proj (x k)) = ∑ j : Fin N, γ j * F (fun k => (A.op ^ (j.val + 1)) (x k)) := by
  classical
  obtain ⟨N, γ, hγ⟩ := top_interpolation (M := M) A.eig A.eig_mem
  refine ⟨N, γ, fun F x => ?_⟩
  let f : (Fin M → Fin (Module.finrank ℂ E)) → ℂ := fun τ =>
    (∏ k, ⟪A.basis (τ k), x k⟫_ℂ) * F (fun k => A.basis (τ k))
  have expand : ∀ g : Fin (Module.finrank ℂ E) → ℂ,
      F (fun k => ∑ i, (g i * ⟪A.basis i, x k⟫_ℂ) • A.basis i) =
        ∑ τ, (∏ k, g (τ k)) * f τ := by
    intro g
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MultilinearMap.map_smul_univ]
    simp only [f, smul_eq_mul, RingHom.id_apply, Finset.prod_mul_distrib]
    ring
  have hl : F (fun k => A.proj (x k)) = ∑ τ, (if ∀ k, A.eig (τ k) = 1 then f τ else 0) := by
    have : (fun k => A.proj (x k)) = fun k =>
        ∑ i, ((if A.eig i = 1 then (1 : ℂ) else 0) * ⟪A.basis i, x k⟫_ℂ) • A.basis i := by
      funext k
      rw [proj_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [this, expand]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : ∀ k, A.eig (τ k) = 1
    · simp [h]
    · simp only [h, ↓reduceIte]
      obtain ⟨k, hk⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (mem_univ k) (by simp [hk]), zero_mul]
  have hr : ∀ j : ℕ, F (fun k => (A.op ^ (j + 1)) (x k)) =
      ∑ τ, f τ * ((∏ k, A.eig (τ k) : ℝ) : ℂ) ^ (j + 1) := by
    intro j
    simp_rw [op_pow_apply]
    rw [expand]
    refine Finset.sum_congr rfl fun τ _ => ?_
    push_cast
    rw [Finset.prod_pow]
    ring
  rw [hl, hγ f]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr]

end ProjectionAverage

end Average

end SymPlGH.Hardness.Sorted.Channel
