module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWKowalczykDegreeFourMatrices
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Kowalczyk Lemma 54, degree-four spectral case

The characteristic roots of a complex binary matrix with nonzero
discriminant form a distinct pair. We apply this to the two unshifted
transitions in Figure 5.3, then use the exact matrix shifts from the
preceding module. The physical recursive gadgets are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

/-- A complex two-by-two matrix with nonzero quadratic discriminant has
two distinct characteristic roots, with the correct sum and product. -/
theorem complexBinaryMatrix_distinct_charpoly_roots
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdisc : M.trace ^ 2 - 4 * M.det ≠ 0) :
    ∃ r s : ℂ, r ≠ s ∧
      M.charpoly.IsRoot r ∧ M.charpoly.IsRoot s ∧
      M.trace = r + s ∧ M.det = r * s := by
  have hdegree : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]
    norm_num
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root M.charpoly hdegree
  have hrEq : r ^ 2 - M.trace * r + M.det = 0 := by
    simpa [Matrix.charpoly_fin_two] using hr.eq_zero
  let s : ℂ := M.trace - r
  have htrace : M.trace = r + s := by
    dsimp [s]
    ring
  have hdet : M.det = r * s := by
    dsimp [s]
    linear_combination hrEq
  have hsEq : s ^ 2 - M.trace * s + M.det = 0 := by
    rw [htrace, hdet]
    ring
  have hs : M.charpoly.IsRoot s := by
    change M.charpoly.eval s = 0
    simpa [Matrix.charpoly_fin_two] using hsEq
  have hdiscEq : M.trace ^ 2 - 4 * M.det = (r - s) ^ 2 := by
    rw [htrace, hdet]
    ring
  have hrs : r ≠ s := by
    intro heq
    apply hdisc
    rw [hdiscEq, heq, sub_self]
    norm_num
  exact ⟨r, s, hrs, hr, hs, htrace, hdet⟩

/-- Characteristic roots move by the scalar shift when trace and
determinant obey the corresponding two-by-two identities. -/
theorem complexBinaryMatrix_charpoly_root_shift
    (M N : Matrix (Fin 2) (Fin 2) ℂ) (delta r : ℂ)
    (htrace : N.trace = M.trace + 2 * delta)
    (hdet : N.det = M.det + delta * M.trace + delta ^ 2)
    (hr : M.charpoly.IsRoot r) :
    N.charpoly.IsRoot (r + delta) := by
  have hrEq : r ^ 2 - M.trace * r + M.det = 0 := by
    simpa [Matrix.charpoly_fin_two] using hr.eq_zero
  change N.charpoly.eval (r + delta) = 0
  simp only [Matrix.charpoly_fin_two, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [htrace, hdet]
  linear_combination hrEq

/-- The explicit nonvanishing and non-reality assumptions in the
`i=1,j=3` instance of Kowalczyk's Lemma 54. The two discriminants
belong to `M₁,₃` and `M₃,₁`; their shifted partners have the same
discriminants. -/
structure KowalczykDegreeFourRegular (a b : ℂ) : Prop where
  x_ne_zero : kowalczykDegreeFourX a b ≠ 0
  x_ne_one : kowalczykDegreeFourX a b ≠ 1
  x_cube_ne_one : kowalczykDegreeFourX a b ^ 3 ≠ 1
  middle_trace_ne_zero :
    kowalczykDegreeFourY a b + 2 * kowalczykDegreeFourX a b ≠ 0
  m22_factor_ne_zero :
    kowalczykDegreeFourX a b ^ 3 + kowalczykDegreeFourX a b +
      kowalczykDegreeFourY a b ≠ 0
  m40_factor_ne_zero :
    2 * kowalczykDegreeFourX a b ^ 2 + kowalczykDegreeFourY a b ≠ 0
  m13_discriminant_ne_zero :
    (kowalczykDegreeFourY a b + 2) ^ 2 -
      4 * (kowalczykDegreeFourX a b - 1) *
        (kowalczykDegreeFourX a b ^ 3 - 1) ≠ 0
  m31_discriminant_ne_zero :
    (kowalczykDegreeFourY a b + 2 * kowalczykDegreeFourX a b) ^ 2 -
      4 * kowalczykDegreeFourX a b ^ 2 *
        (kowalczykDegreeFourX a b - 1) ^ 2 ≠ 0
  not_both_real :
    (kowalczykDegreeFourX a b).im ≠ 0 ∨
      (kowalczykDegreeFourY a b).im ≠ 0

/-- Spectral conclusion used by the nonscalar-power lemma. -/
def BinaryComplexNonsingularUnequalNormSpectrum
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M.det ≠ 0 ∧
    ∃ r s : ℂ, r ∈ spectrum ℂ M ∧ s ∈ spectrum ℂ M ∧
      ‖r‖ ≠ ‖s‖

/-- The spectral conclusion supplies actual nonzero `mulVec`
eigenvectors, so the selected transition has no positive scalar power. -/
theorem BinaryComplexNonsingularUnequalNormSpectrum.no_scalar_positive_power
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : BinaryComplexNonsingularUnequalNormSpectrum M)
    (n : ℕ) (hn : 0 < n) (scalar : ℂ) :
    M ^ n ≠ scalar • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨_, r, s, hr, hs, hnorm⟩ := h
  have hrLin : Module.End.HasEigenvalue M.toLin' r := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    simpa only [Matrix.spectrum_toLin'] using hr
  have hsLin : Module.End.HasEigenvalue M.toLin' s := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    simpa only [Matrix.spectrum_toLin'] using hs
  obtain ⟨v, hv⟩ := hrLin.exists_hasEigenvector
  obtain ⟨w, hw⟩ := hsLin.exists_hasEigenvector
  have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  have hw0 : w ≠ 0 := (Module.End.hasEigenvector_iff.mp hw).2
  have hvEq : M *ᵥ v = r • v := by
    simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  have hwEq : M *ᵥ w = s • w := by
    simpa only [Matrix.toLin'_apply] using hw.apply_eq_smul
  exact complexTransition_noScalarPositivePower
    M v w hv0 hw0 r s hvEq hwEq hnorm n hn scalar

end SymPlGH.Bridge
