module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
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
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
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
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Joint spectral resolution of commuting Hermitian matrices

Lemma 15.21 (both algebras are diagonalised by their minimal
projections `e_i` on `X` and `f_k` on `Y`). A commuting family of Hermitian matrices has a common
resolution of the identity into orthogonal projections on each of which every member acts as
a scalar; the projections commute with everything that commutes with the family.

* `spectralProj H λ`: the spectral projection of a Hermitian `H` at `λ`, by the continuous
  functional calculus; `spectralProj_idem`, `spectralProj_herm`, `spectralProj_mul_ne`,
  `sum_spectralProj`, `mul_spectralProj`, `spectralProj_commute`.
* `JointResolution T s`: the resolution for the members `T k`, `k ∈ s`;
  `exists_jointResolution`: it exists for every finite set of pairwise commuting Hermitian
  members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The spectrum of a Hermitian matrix as a finite set. -/
def spectrumFinset (H : Matrix n n ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues

/-- The finite spectrum of a Hermitian matrix consists of its real spectrum. -/
theorem mem_spectrumFinset {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : ℝ) :
    x ∈ spectrumFinset H hH ↔ x ∈ spectrum ℝ H := by
  rw [hH.spectrum_real_eq_range_eigenvalues, spectrumFinset, Finset.mem_image]
  simp

/-- Every real function is continuous on the finite spectrum of a Hermitian matrix. -/
theorem continuousOn_spectrum {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) := by
  have : (spectrum ℝ H).Finite := by
    rw [hH.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _
  exact this.continuousOn f

/-- The indicator of one point. -/
def pointIndicator (lam : ℝ) : ℝ → ℝ := fun x => if x = lam then 1 else 0

/-- The spectral projection of a Hermitian matrix at `λ`. -/
def spectralProj (H : Matrix n n ℂ) (lam : ℝ) : Matrix n n ℂ := cfc (pointIndicator lam) H

section Spectral

variable {H : Matrix n n ℂ} (hH : H.IsHermitian)
include hH

/-- Each spectral projection is idempotent. -/
theorem spectralProj_idem (lam : ℝ) : spectralProj H lam * spectralProj H lam = spectralProj H lam := by
  unfold spectralProj
  rw [← cfc_mul _ _ H (continuousOn_spectrum hH _) (continuousOn_spectrum hH _)]
  congr 1
  funext x
  simp only [pointIndicator]
  split_ifs <;> norm_num

/-- Each spectral projection is self-adjoint. -/
theorem spectralProj_herm (lam : ℝ) : (spectralProj H lam)ᴴ = spectralProj H lam := by
  have : IsSelfAdjoint (spectralProj H lam) := cfc_predicate _ _
  exact this

/-- Spectral projections for distinct values are orthogonal. -/
theorem spectralProj_mul_ne {lam mu : ℝ} (h : lam ≠ mu) :
    spectralProj H lam * spectralProj H mu = 0 := by
  unfold spectralProj
  rw [← cfc_mul _ _ H (continuousOn_spectrum hH _) (continuousOn_spectrum hH _)]
  have : (fun x => pointIndicator lam x * pointIndicator mu x) = fun _ => 0 := by
    funext x
    simp only [pointIndicator]
    split_ifs with h1 h2 <;> simp_all
  rw [this, cfc_const_zero]

/-- The spectral projections over the spectrum sum to the identity. -/
theorem sum_spectralProj : ∑ lam ∈ spectrumFinset H hH, spectralProj H lam = 1 := by
  unfold spectralProj
  rw [← cfc_sum (fun lam => pointIndicator lam) H (spectrumFinset H hH)
    (fun i _ => continuousOn_spectrum hH _)]
  rw [← cfc_one ℝ H hH.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  simp only [Finset.sum_apply, pointIndicator, Pi.one_apply]
  rw [Finset.sum_ite_eq]
  simp [(mem_spectrumFinset hH x).mpr hx]

/-- `H` acts on the range of its spectral projection at `λ` as multiplication by `λ`. -/
theorem mul_spectralProj (lam : ℝ) : H * spectralProj H lam = (lam : ℂ) • spectralProj H lam := by
  unfold spectralProj
  have hid : cfc (fun x : ℝ => x) H = H := cfc_id' ℝ H hH.isSelfAdjoint
  have step : H * cfc (pointIndicator lam) H =
      cfc (fun x : ℝ => x) H * cfc (pointIndicator lam) H := by rw [hid]
  rw [step, ← cfc_mul _ _ H (continuousOn_spectrum hH _) (continuousOn_spectrum hH _)]
  have e : (fun x => x * pointIndicator lam x) = fun x => lam * pointIndicator lam x := by
    funext x
    simp only [pointIndicator]
    split_ifs with h <;> simp [h]
  rw [e, cfc_const_mul _ _ H (continuousOn_spectrum hH _)]
  rw [show ((lam : ℂ) • cfc (pointIndicator lam) H) = (lam : ℝ) • cfc (pointIndicator lam) H from
    (RCLike.real_smul_eq_coe_smul (K := ℂ) lam _).symm]

omit hH in
/-- Every matrix commuting with `H` commutes with its spectral projections. -/
theorem spectralProj_commute {b : Matrix n n ℂ} (hb : Commute H b) (lam : ℝ) :
    Commute (spectralProj H lam) b :=
  Commute.cfc_real hb _

end Spectral

/-- A joint resolution of the members `T k`, `k ∈ s`: orthogonal projections, pairwise
orthogonal, summing to `1`, on each of which every member acts as a real scalar, commuting with
everything that commutes with the members. -/
structure JointResolution {ι : Type} (T : ι → Matrix n n ℂ) (s : Finset ι) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  P : J → Matrix n n ℂ
  idem : ∀ j, P j * P j = P j
  herm : ∀ j, (P j)ᴴ = P j
  orth : ∀ i j, i ≠ j → P i * P j = 0
  sum : ∑ j, P j = 1
  scalar : ∀ k ∈ s, ∀ j, ∃ c : ℝ, T k * P j = (c : ℂ) • P j
  commute : ∀ b, (∀ k ∈ s, Commute (T k) b) → ∀ j, Commute (P j) b

attribute [instance] JointResolution.fin JointResolution.dec

/-- **(Lemma 15.21), the diagonalisation.** A pairwise commuting family of Hermitian matrices has a
joint resolution on every finite set of members. -/
theorem exists_jointResolution {ι : Type} [DecidableEq ι] (T : ι → Matrix n n ℂ)
    (herm : ∀ k, (T k).IsHermitian) (comm : ∀ k l, Commute (T k) (T l)) (s : Finset ι) :
    Nonempty (JointResolution T s) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{
      J := Unit
      P := fun _ => 1
      idem := fun _ => Matrix.one_mul 1
      herm := fun _ => conjTranspose_one
      orth := fun i j h => absurd (Subsingleton.elim i j) h
      sum := by simp
      scalar := fun k hk => absurd hk (Finset.notMem_empty k)
      commute := fun b _ _ => Commute.one_left b }⟩
  | insert k s hk ih =>
    obtain ⟨R⟩ := ih
    let S := spectrumFinset (T k) (herm k)
    let p : ℝ → Matrix n n ℂ := spectralProj (T k)
    have pcomm : ∀ (lam : ℝ) j, Commute (p lam) (R.P j) := by
      intro lam j
      refine (R.commute (p lam) (fun k' _ => ?_) j).symm
      exact (spectralProj_commute (comm k k') lam).symm
    refine ⟨{
      J := S × R.J
      P := fun lj => p lj.1 * R.P lj.2
      idem := ?_
      herm := ?_
      orth := ?_
      sum := ?_
      scalar := ?_
      commute := ?_ }⟩
    · rintro ⟨lam, j⟩
      calc p lam * R.P j * (p lam * R.P j) = p lam * p lam * (R.P j * R.P j) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.P j), ← (pcomm lam j).eq]
            simp only [Matrix.mul_assoc]
        _ = p lam * R.P j := by rw [spectralProj_idem (herm k), R.idem]
    · rintro ⟨lam, j⟩
      rw [conjTranspose_mul, R.herm, spectralProj_herm (herm k), (pcomm lam j).eq]
    · rintro ⟨lam, j⟩ ⟨mu, i⟩ h
      have e : p lam * R.P j * (p mu * R.P i) = p lam * p mu * (R.P j * R.P i) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.P j), ← (pcomm mu j).eq]
        simp only [Matrix.mul_assoc]
      rw [e]
      by_cases hl : (lam : ℝ) = mu
      · have hj : j ≠ i := by
          intro hji; apply h; rw [hji]; exact Prod.ext (Subtype.ext hl) rfl
        rw [R.orth j i hj, Matrix.mul_zero]
      · rw [spectralProj_mul_ne (herm k) hl, Matrix.zero_mul]
    · rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, R.sum, Matrix.mul_one]
      rw [Finset.sum_coe_sort S (fun lam => p lam)]
      exact sum_spectralProj (herm k)
    · rintro k' hk' ⟨lam, j⟩
      rcases Finset.mem_insert.mp hk' with rfl | hs
      · exact ⟨lam, by rw [← Matrix.mul_assoc, mul_spectralProj (herm k'), Matrix.smul_mul]⟩
      · obtain ⟨c, hc⟩ := R.scalar k' hs j
        refine ⟨c, ?_⟩
        rw [← Matrix.mul_assoc, ← (spectralProj_commute (comm k k') lam).eq, Matrix.mul_assoc, hc,
          Matrix.mul_smul]
    · rintro b hb ⟨lam, j⟩
      have h1 : Commute (p lam) b := spectralProj_commute (hb k (Finset.mem_insert_self k s)) lam
      have h2 : Commute (R.P j) b := R.commute b (fun k' hk' => hb k' (Finset.mem_insert_of_mem hk')) j
      exact h1.mul_left h2

end SymPlGH.Evaluation.Odd.Matching
