module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWTransitionNormPowerObstruction
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Tactic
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
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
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
# A real cubic coefficient test for unequal eigenvalue norms

If three complex roots have a common nonzero norm, the real
coefficients of their monic polynomial obey `C³ = B³ D`.
The test works with multiplicities and does not need a simple spectrum.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix ComplexConjugate
open Polynomial

/-- For a real cubic `X ^ 3 + B X ^ 2 + C X + D` with `D ≠ 0` whose roots have equal norms, `C ^ 3
    = B ^ 3 * D`. -/
theorem guoWilliamsRealCubic_equalNorm_coefficients
    (B C D : ℝ) (r s t : ℂ)
    (constant : -(r * s * t) = (D : ℂ)) (nonzero : D ≠ 0)
    (quadratic : -(r + s + t) = (B : ℂ))
    (linear : r * s + r * t + s * t = (C : ℂ))
    (ns : ‖s‖ = ‖r‖) (nt : ‖t‖ = ‖r‖) :
    C ^ 3 = B ^ 3 * D := by
  let q : ℂ := (‖r‖ : ℂ) ^ 2
  have qr : r * conj r = q := Complex.mul_conj' r
  have qs : s * conj s = q := by simpa only [ns, q] using Complex.mul_conj' s
  have qt : t * conj t = q := by simpa only [nt, q] using Complex.mul_conj' t
  have rNonzero : r ≠ 0 := by
    intro zero
    have dZero : (D : ℂ) = 0 := by simp [← constant, zero]
    exact nonzero (by exact_mod_cast dZero)
  have q_nonzero : q ≠ 0 := pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr rNonzero)
  have conjugated : -(conj r + conj s + conj t) = (B : ℂ) := by
    have relation := congrArg (starRingEnd ℂ) quadratic
    simpa using relation
  have compare : (C : ℂ) * q = (D : ℂ) * (B : ℂ) := by
    calc
      _ = (r * s + r * t + s * t) * q := by rw [linear]
      _ = -(r * s * t) * (-(conj r + conj s + conj t)) := by
        linear_combination -(s * t) * qr - (r * t) * qs - (r * s) * qt
      _ = _ := by rw [constant, conjugated]
  have detNorm : (D : ℂ) ^ 2 = q ^ 3 := by
    calc
      _ = (D : ℂ) * conj (D : ℂ) := by simp [pow_two]
      _ = (r * conj r) * (s * conj s) * (t * conj t) := by
        rw [← constant]
        simp only [map_neg, map_mul, neg_mul_neg]
        ring
      _ = _ := by rw [qr, qs, qt]; ring
  have square : (C : ℂ) ^ 2 = q * (B : ℂ) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 q_nonzero)
    calc
      _ = ((C : ℂ) * q) ^ 2 := by ring
      _ = q ^ 3 * (B : ℂ) ^ 2 := by rw [compare, mul_pow, detNorm]
      _ = _ := by ring
  have realEquation : (C : ℂ) ^ 3 = (B : ℂ) ^ 3 * (D : ℂ) := by
    calc
      _ = (C : ℂ) * (C : ℂ) ^ 2 := by ring
      _ = ((C : ℂ) * q) * (B : ℂ) ^ 2 := by rw [square, mul_assoc]
      _ = _ := by rw [compare]; ring
  exact_mod_cast realEquation

private noncomputable def monicCubic (B C D : ℂ) : ℂ[X] :=
  X ^ 3 + Polynomial.C B * X ^ 2 + Polynomial.C C * X + Polynomial.C D

private theorem monicCubic_coeff_two (B C D : ℂ) : (monicCubic B C D).coeff 2 = B := by
  simp [monicCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private theorem monicCubic_coeff_one (B C D : ℂ) : (monicCubic B C D).coeff 1 = C := by
  simp [monicCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private theorem monicCubic_coeff_zero (B C D : ℂ) : (monicCubic B C D).coeff 0 = D := by
  simp [monicCubic, Polynomial.coeff_add, Polynomial.coeff_X_pow]

/-- An exact real coefficient obstruction produces two actual
spectral values of unequal norm for the complex transfer. -/
theorem guoWilliamsRealCubic_some_unequalNorm
    (M : Matrix (Fin 3) (Fin 3) ℂ) (B C D : ℝ)
    (quadratic : M.charpoly.coeff 2 = (B : ℂ))
    (linear : M.charpoly.coeff 1 = (C : ℂ))
    (constant : M.charpoly.coeff 0 = (D : ℂ))
    (nonzero : D ≠ 0) (obstruction : C ^ 3 ≠ B ^ 3 * D) :
    ∃ r s : ℂ, r ∈ spectrum ℂ M ∧ s ∈ spectrum ℂ M ∧ ‖r‖ ≠ ‖s‖ := by
  have dim : M.charpoly.natDegree = 3 := by simp
  have card : M.charpoly.roots.card = M.charpoly.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨r, s, t, roots⟩ := Multiset.card_eq_three.mp (card.trans dim)
  have factors : M.charpoly = (X - Polynomial.C r) * (X - Polynomial.C s) * (X - Polynomial.C t) := by
    have prod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq M.charpoly_monic card
    rw [roots] at prod
    simpa [mul_assoc] using prod.symm
  have rSpectrum : r ∈ spectrum ℂ M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (by
    unfold Polynomial.IsRoot
    simp [factors])
  have sSpectrum : s ∈ spectrum ℂ M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (by
    unfold Polynomial.IsRoot
    simp [factors])
  have tSpectrum : t ∈ spectrum ℂ M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (by
    unfold Polynomial.IsRoot
    simp [factors])
  by_cases sNorm : ‖s‖ = ‖r‖
  · by_cases tNorm : ‖t‖ = ‖r‖
    · have expanded : M.charpoly =
          monicCubic (-(r + s + t)) (r * s + r * t + s * t) (-(r * s * t)) := by
        rw [factors, monicCubic]
        simp only [map_neg, map_add, map_mul]
        ring
      have q : -(r + s + t) = (B : ℂ) := by
        have eqn := congrArg (fun p : ℂ[X] => p.coeff 2) expanded
        rw [quadratic, monicCubic_coeff_two] at eqn
        exact eqn.symm
      have l : r * s + r * t + s * t = (C : ℂ) := by
        have eqn := congrArg (fun p : ℂ[X] => p.coeff 1) expanded
        rw [linear, monicCubic_coeff_one] at eqn
        exact eqn.symm
      have c : -(r * s * t) = (D : ℂ) := by
        have eqn := congrArg (fun p : ℂ[X] => p.coeff 0) expanded
        rw [constant, monicCubic_coeff_zero] at eqn
        exact eqn.symm
      exact (obstruction (guoWilliamsRealCubic_equalNorm_coefficients B C D r s t c nonzero q l sNorm tNorm)).elim
    · exact ⟨t, r, tSpectrum, rSpectrum, tNorm⟩
  · exact ⟨s, r, sSpectrum, rSpectrum, sNorm⟩

private theorem complexRightEigenvector_of_spectrum
    (M : Matrix (Fin 3) (Fin 3) ℂ) {r : ℂ} (hr : r ∈ spectrum ℂ M) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ M *ᵥ v = r • v := by
  have linear : Module.End.HasEigenvalue M.toLin' r := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    simpa only [Matrix.spectrum_toLin'] using hr
  obtain ⟨v, isVector⟩ := linear.exists_hasEigenvector
  exact ⟨v, (Module.End.hasEigenvector_iff.mp isVector).2,
    by simpa only [Matrix.toLin'_apply] using isVector.apply_eq_smul⟩

/-- The real cubic coefficient test passes nonsingularity and
non-torsion of the transition back to the original coefficient field. -/
theorem guoWilliamsRealCubic_originalField {K : Type*} [Field K]
    (embed : K →+* ℂ) (M : Matrix (Fin 3) (Fin 3) K) (B C D : ℝ)
    (quadratic : (embed.mapMatrix M).charpoly.coeff 2 = (B : ℂ))
    (linear : (embed.mapMatrix M).charpoly.coeff 1 = (C : ℂ))
    (constant : (embed.mapMatrix M).charpoly.coeff 0 = (D : ℂ))
    (nonzero : D ≠ 0) (obstruction : C ^ 3 ≠ B ^ 3 * D) :
    IsUnit M ∧ ∀ k : ℕ, 0 < k → ∀ scalar : K, M ^ k ≠ scalar • (1 : Matrix (Fin 3) (Fin 3) K) := by
  let complexM := embed.mapMatrix M
  obtain ⟨r, s, rSpectrum, sSpectrum, norms⟩ :=
    guoWilliamsRealCubic_some_unequalNorm complexM B C D quadratic linear constant nonzero obstruction
  obtain ⟨v, vNonzero, vValue⟩ := complexRightEigenvector_of_spectrum complexM rSpectrum
  obtain ⟨w, wNonzero, wValue⟩ := complexRightEigenvector_of_spectrum complexM sSpectrum
  constructor
  · apply (Matrix.isUnit_iff_isUnit_det M).mpr
    apply isUnit_iff_ne_zero.mpr
    intro detZero
    have mapped : complexM.det = 0 := by
      change (embed.mapMatrix M).det = 0
      rw [← embed.map_det M, detZero, map_zero]
    have sign := Matrix.det_eq_sign_charpoly_coeff complexM
    have coefficient : complexM.charpoly.coeff 0 = (D : ℂ) := constant
    rw [coefficient, mapped] at sign
    have dZero : (D : ℂ) = 0 := by simpa using sign.symm
    exact nonzero (by exact_mod_cast dZero)
  · exact transition_noScalarPositivePower_of_complexEmbedding embed M v w
      vNonzero wNonzero r s vValue wValue norms

end SymPlGH.Bridge
