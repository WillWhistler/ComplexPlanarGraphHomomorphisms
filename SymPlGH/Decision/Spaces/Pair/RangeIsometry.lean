module

public import Mathlib.Analysis.Matrix.Spectrum
public import SymPlGH.Core.MixedMatrixWord
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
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
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.IrreducibleDef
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
# Isometries onto the ranges of projection matrices

See Theorem 45.2. Every self-adjoint idempotent matrix `P` is `v v^*` for an
isometry `v` (`v^* v = 1`) from coordinates `Fin r` (`exists_isometry_of_projection`): the
columns of `v` are the eigenvectors of `P` at the eigenvalue one. `rangeIsometry` fixes such an
isometry, the permutation matrix of an enumeration when `P = 1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Pair

open Matrix OrderedCoordinateMatrix
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **A projection matrix is `v v^*` for an isometry `v`.** -/
theorem exists_isometry_of_projection (P : Matrix I I ℂ) (hP : Pᴴ = P) (hP2 : P * P = P) :
    ∃ (r : ℕ) (v : Matrix I (Fin r) ℂ), vᴴ * v = 1 ∧ v * vᴴ = P := by
  classical
  have hA : P.IsHermitian := hP
  let U : Matrix I I ℂ := (hA.eigenvectorUnitary : Matrix I I ℂ)
  have hU₁ : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU₂ : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let dd : I → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  have hspec : P = U * diagonal dd * Uᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h
    exact h
  have hidem : ∀ i, dd i * dd i = dd i := by
    have h2 : diagonal dd * diagonal dd = diagonal dd := by
      have e : diagonal dd = Uᴴ * P * U := by
        rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hU₁, Matrix.mul_one, ← Matrix.mul_assoc,
          hU₁, Matrix.one_mul]
      rw [e]
      calc Uᴴ * P * U * (Uᴴ * P * U) = Uᴴ * P * (U * Uᴴ) * P * U := by
            simp only [Matrix.mul_assoc]
        _ = Uᴴ * P * U := by rw [hU₂, Matrix.mul_one, Matrix.mul_assoc Uᴴ P P, hP2]
    intro i
    have := congrFun (congrFun h2 i) i
    simpa [diagonal_mul_diagonal] using this
  have h01 : ∀ i, dd i = 0 ∨ dd i = 1 := by
    intro i
    have h := hidem i
    have : dd i * (dd i - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  let S := {i : I // dd i = 1}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let f : Fin (Fintype.card S) → I := fun k => (e k).1
  have hf : Function.Injective f := fun k l h => e.injective (Subtype.ext h)
  refine ⟨Fintype.card S, U.submatrix id f, ?_, ?_⟩
  · ext k l
    have h := congrFun (congrFun hU₁ (f k)) (f l)
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id] at h ⊢
    rw [h, Matrix.one_apply, Matrix.one_apply]
    exact if_congr hf.eq_iff rfl rfl
  · ext x y
    have rhs : (U * diagonal dd * Uᴴ) x y = ∑ i, U x i * dd i * star (U y i) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, conjTranspose_apply]
    rw [hspec, rhs]
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
    rw [show (∑ k : Fin (Fintype.card S), U x (f k) * star (U y (f k))) =
        ∑ s : S, U x s.1 * star (U y s.1) from
      Equiv.sum_comp e (fun s : S => U x s.1 * star (U y s.1))]
    have term : ∀ i, U x i * dd i * star (U y i) =
        if dd i = 1 then U x i * star (U y i) else 0 := by
      intro i
      rcases h01 i with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => term i), ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun i => dd i = 1) (p := fun i => dd i = 1)
      (fun i => by simp) (fun i => U x i * star (U y i))).symm

/-- A fixed isometry onto the range of a matrix: the permutation matrix of an enumeration for
the identity, an isometry of `exists_isometry_of_projection` for another projection. -/
def isoData (P : Matrix I I ℂ) : Σ r : ℕ, Matrix I (Fin r) ℂ :=
  if P = 1 then ⟨Fintype.card I, ofEquiv (Fintype.equivFin I).symm⟩
  else if h : Pᴴ = P ∧ P * P = P then
    ⟨(exists_isometry_of_projection P h.1 h.2).choose,
      (exists_isometry_of_projection P h.1 h.2).choose_spec.choose⟩
  else ⟨0, 0⟩

/-- The rank of a projection matrix. -/
def isoRank (P : Matrix I I ℂ) : ℕ := (isoData P).1

/-- The isometry onto the range of a projection matrix. -/
def isoMat (P : Matrix I I ℂ) : Matrix I (Fin (isoRank P)) ℂ := (isoData P).2

/-- For a self-adjoint idempotent `P`, the isometry `isoMat P` has range projection `P`. -/
theorem isoMat_spec {P : Matrix I I ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) :
    (isoMat P)ᴴ * isoMat P = 1 ∧ isoMat P * (isoMat P)ᴴ = P := by
  have key : ∀ σ : Σ r : ℕ, Matrix I (Fin r) ℂ, σ = isoData P → σ.2ᴴ * σ.2 = 1 ∧ σ.2 * σ.2ᴴ = P := by
    rintro σ rfl
    unfold isoData
    by_cases h1 : P = 1
    · subst h1
      rw [ite_eq_left_of_eq_true _ _ (eq_self _)]
      refine ⟨?_, ?_⟩
      · show (ofEquiv (Fintype.equivFin I).symm)ᴴ * ofEquiv (Fintype.equivFin I).symm = 1
        rw [ofEquiv_adj, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]
      · show ofEquiv (Fintype.equivFin I).symm * (ofEquiv (Fintype.equivFin I).symm)ᴴ = 1
        rw [ofEquiv_adj, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), dite_eq_left_of_eq_true (eq_true ⟨hP, hP2⟩)]
      exact (exists_isometry_of_projection P hP hP2).choose_spec.choose_spec
  exact key _ rfl

/-- The isometry of the `1 × 1` identity has entry `1`. -/
theorem isoMat_one_unit (k : Fin (isoRank (1 : Matrix Unit Unit ℂ))) :
    isoMat (1 : Matrix Unit Unit ℂ) () k = 1 := by
  have key : ∀ σ : Σ r : ℕ, Matrix Unit (Fin r) ℂ, σ = isoData (1 : Matrix Unit Unit ℂ) →
      ∀ k, σ.2 () k = 1 := by
    rintro σ rfl k
    revert k
    unfold isoData
    rw [ite_eq_left_of_eq_true _ _ (eq_self _)]
    intro k
    show ofEquiv (Fintype.equivFin Unit).symm () k = 1
    rw [ofEquiv_apply]
    exact ite_eq_left_of_eq_true _ _ (eq_true (Subsingleton.elim _ _))
  exact key _ rfl k

/-- The `1 × 1` identity has rank one. -/
theorem isoRank_one_unit : isoRank (1 : Matrix Unit Unit ℂ) = 1 := by
  unfold isoRank isoData
  rw [ite_eq_left_of_eq_true _ _ (eq_self _)]
  rfl
