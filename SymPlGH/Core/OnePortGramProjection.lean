module

public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.Analysis.Matrix.PosDef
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
# Projectors of one-port reduced Grams

Finite rays of the series powers of a nonzero positive Gram force
one positive eigenvalue, so the Gram is a positive multiple of a
projector. Idempotence determines the projector on that ray.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix ComplexOrder ComplexConjugate

/-- An idempotent is determined by its ray, including the zero ray. -/
theorem eq_of_projectiveRay_eq_of_idempotent {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {P Q : A} (ip : IsIdempotentElem P) (iq : IsIdempotentElem Q)
    (equal : projectiveRay K P = projectiveRay K Q) : P = Q := by
  obtain ⟨u, hu⟩ := (projectiveRay_eq_iff K P Q).mp equal
  let c : K := u
  change c • P = Q at hu
  by_cases hzero : P = 0
  · simpa [hzero] using hu
  have products : (c * c) • P = c • P := by
    calc
      (c * c) • P = (c * c) • (P * P) := congrArg ((c * c) • ·) ip.eq.symm
      _ = (c • P) * (c • P) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = c • P := by rw [hu, iq.eq]
  have hz : (c * c - c) • P = 0 := by rw [sub_smul, products, sub_self]
  have scalar : c * c = c := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hzero)
  have one : c = 1 := mul_left_cancel₀ (Units.ne_zero u) (scalar.trans (mul_one c).symm)
  simpa only [one, one_smul] using hu

/-- A finite set of rays contains only finitely many idempotents. -/
theorem finite_idempotents_of_finite_projectiveRays {K A : Type*}
    [Field K] [Ring A] [Algebra K A] (S : Set (Submodule K A)) (finite : S.Finite) :
    {P : A | IsIdempotentElem P ∧ projectiveRay K P ∈ S}.Finite := by
  apply Set.Finite.of_injOn (f := projectiveRay K) (t := S) _ _ finite
  · exact fun _ h => h.2
  · exact fun _ hP _ hQ h => eq_of_projectiveRay_eq_of_idempotent hP.1 hQ.1 h

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Finite rays of positive powers of a nonzero positive
semidefinite matrix give a unique positive eigenvalue. -/
theorem exists_positive_eigenvalue_of_finite_powerRays
    (G : Matrix I I ℂ) (psd : G.PosSemidef) (nonzero : G ≠ 0)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ (G ^ (n + 1)))).Finite) :
    ∃ mu > 0, ∀ i, psd.isHermitian.eigenvalues i = 0 ∨ psd.isHermitian.eigenvalues i = mu := by
  let ray (n : ℕ) := projectiveRay ℂ (G ^ (n + 1))
  have notInjective : ¬ Function.Injective ray :=
    fun h => (Set.infinite_of_injective_forall_mem h (fun n => Set.mem_range_self n)).not_finite finite
  unfold Function.Injective at notInjective
  push Not at notInjective
  obtain ⟨m, n, same, different⟩ := notInjective
  have collision : ∃ a b, a < b ∧ ray a = ray b := by
    rcases lt_or_gt_of_ne different with h | h
    · exact ⟨m, n, h, same⟩
    · exact ⟨n, m, h, same.symm⟩
  obtain ⟨a, b, hab, eq⟩ := collision
  obtain ⟨u, hu⟩ := (projectiveRay_eq_iff ℂ _ _).mp eq
  let Φ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) (star psd.isHermitian.eigenvectorUnitary)
  let eigen := psd.isHermitian.eigenvalues
  have diag : Φ G = Matrix.diagonal (fun i => (eigen i : ℂ)) :=
    psd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have transport := congrArg Φ hu
  change Φ ((u : ℂ) • (G ^ (a + 1))) = Φ (G ^ (b + 1)) at transport
  rw [map_smul, map_pow, map_pow, diag, Matrix.diagonal_pow, Matrix.diagonal_pow] at transport
  have scalarEq (i : I) (hi : 0 < eigen i) :
      (eigen i : ℂ) ^ (b - a) = (u : ℂ) := by
    have h := congrArg (fun A : Matrix I I ℂ => A i i) transport
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, Pi.pow_apply] at h
    apply mul_left_cancel₀ (pow_ne_zero (a + 1) (Complex.ofReal_ne_zero.mpr hi.ne'))
    have exponent : b + 1 = (a + 1) + (b - a) := by omega
    have split : (eigen i : ℂ) ^ (b + 1) = (eigen i : ℂ) ^ (a + 1) * (eigen i : ℂ) ^ (b - a) :=
      (congrArg ((eigen i : ℂ) ^ ·) exponent).trans (pow_add _ _ _)
    rw [← split, ← h, mul_comm]
  obtain ⟨i, hi⟩ : ∃ i, 0 < eigen i := by
    by_contra noPos
    push Not at noPos
    have hz : psd.isHermitian.eigenvalues = 0 := by
      funext i
      exact le_antisymm (noPos i) (psd.eigenvalues_nonneg i)
    exact nonzero ((psd.isHermitian.eigenvalues_eq_zero_iff).mp hz)
  refine ⟨eigen i, hi, fun j => ?_⟩
  rcases (psd.eigenvalues_nonneg j).eq_or_lt with zero | hj
  · exact Or.inl zero.symm
  · right
    apply (pow_left_inj₀ (psd.eigenvalues_nonneg j) hi.le (Nat.sub_ne_zero_of_lt hab)).mp
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_pow, scalarEq j hj, scalarEq i hi]

/-- The nonzero Gram is a positive real multiple of a nonzero
Hermitian idempotent. -/
theorem exists_projector_of_finite_psd_powerRays
    (G : Matrix I I ℂ) (psd : G.PosSemidef) (nonzero : G ≠ 0)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ (G ^ (n + 1)))).Finite) :
    ∃ mu : ℝ, 0 < mu ∧ ∃ P : Matrix I I ℂ,
      P.IsHermitian ∧ IsIdempotentElem P ∧ P ≠ 0 ∧ G = (mu : ℂ) • P := by
  obtain ⟨mu, positive, modes⟩ := exists_positive_eigenvalue_of_finite_powerRays G psd nonzero finite
  have hmu : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr positive.ne'
  let P := (mu : ℂ)⁻¹ • G
  have reconstruct : G = (mu : ℂ) • P := by
    rw [show P = (mu : ℂ)⁻¹ • G from rfl, smul_smul, mul_inv_cancel₀ hmu, one_smul]
  have hp : P ≠ 0 := by
    intro h
    apply nonzero
    rw [reconstruct, h, smul_zero]
  let C := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) (star psd.isHermitian.eigenvectorUnitary)
  have diag : C G = Matrix.diagonal (fun i => (psd.isHermitian.eigenvalues i : ℂ)) :=
    psd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hid : IsIdempotentElem P := by
    apply C.injective
    change C (P * P) = C P
    have pdiag : C P = Matrix.diagonal (fun i =>
        (mu : ℂ)⁻¹ * (psd.isHermitian.eigenvalues i : ℂ)) := by
      change C ((mu : ℂ)⁻¹ • G) = _
      rw [map_smul, diag]
      ext i j
      by_cases h : i = j
      · subst j
        simp [Matrix.smul_apply, smul_eq_mul]
      · simp [Matrix.smul_apply, h]
    rw [map_mul, pdiag, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rcases modes i with zero | same
    · simp [zero]
    · simp [same, inv_mul_cancel₀ hmu]
  have herm : P.IsHermitian := by
    apply psd.isHermitian.smul
    change conj ((mu : ℂ)⁻¹) = (mu : ℂ)⁻¹
    rw [map_inv₀, Complex.conj_ofReal]
  exact ⟨mu, positive, P, herm, hid, hp, reconstruct⟩

end SymPlGH
