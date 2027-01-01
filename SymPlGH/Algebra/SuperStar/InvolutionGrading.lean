module

public import SymPlGH.Algebra.Super.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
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
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# An involutive automorphism of a full matrix algebra is a diagonal grading in adapted coordinates

Section 15 (at a component the column is a full matrix algebra), and the
parity of Section 15 on the host, read through the chart.

Let `θ` be a linear map of `Matrix n n ℂ` that is multiplicative, unital, involutive (`θ ∘ θ = id`)
and unitary for the Hilbert–Schmidt form `⟨x, y⟩ = Tr(xᴴ y)`. Then:

* `θ` keeps the trace and commutes with the adjoint (`InvolutionData.trace_map`,
  `InvolutionData.map_conjTranspose`);
* `θ` is the conjugation by a unitary (`InvolutionData.exists_unitary`): for a fixed matrix unit the
  matrix `g = ∑_i θ(E_{i i₀}) E_{b i}` intertwines `θ(x) g = g x`, and `gᴴ g` is central, hence a
  positive multiple of `1`;
* `θ` is the conjugation by a self-adjoint unitary involution `γ₀` (the square of the unitary is a
  scalar of modulus one, removed by a square root);
* diagonalising `γ₀` by the spectral theorem, there are a unitary `U` and parities `par` with
  `θ x = (U Γ Uᴴ) x (U Γ Uᴴ)`, `Γ = gradingOp par` (`exists_unitary_gradingOp_of_involution`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Two matrices with equal trace pairings against every matrix are equal. -/
theorem eq_of_trace_mul_eq {a b : Matrix n n ℂ} (h : ∀ y, (a * y).trace = (b * y).trace) : a = b := by
  ext i j
  have := h (single j i 1)
  simpa [trace_mul_single] using this

/-- **An involutive Hilbert–Schmidt-unitary algebra automorphism of `Matrix n n ℂ`.** -/
structure InvolutionData (θ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop where
  map_mul : ∀ x y, θ (x * y) = θ x * θ y
  map_one : θ 1 = 1
  invol : ∀ x, θ (θ x) = x
  inner : ∀ x y, ((θ x)ᴴ * θ y).trace = (xᴴ * y).trace

namespace InvolutionData

variable {θ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : InvolutionData θ)
include h

/-- The involutive automorphism preserves the trace. -/
theorem trace_map (a : Matrix n n ℂ) : (θ a).trace = a.trace := by
  have := h.inner 1 a
  rwa [h.map_one, conjTranspose_one, Matrix.one_mul, Matrix.one_mul] at this

/-- The involution commutes with the conjugate transpose. -/
theorem map_conjTranspose (x : Matrix n n ℂ) : θ xᴴ = (θ x)ᴴ := by
  symm
  apply eq_of_trace_mul_eq
  intro y
  calc ((θ x)ᴴ * y).trace = ((θ x)ᴴ * θ (θ y)).trace := by rw [h.invol]
    _ = (xᴴ * θ y).trace := h.inner x (θ y)
    _ = (θ (xᴴ * θ y)).trace := (h.trace_map _).symm
    _ = (θ xᴴ * y).trace := by rw [h.map_mul, h.invol]

/-- The involutive automorphism is injective. -/
theorem injective : Function.Injective θ := fun x y e => by
  rw [← h.invol x, ← h.invol y, e]

/-- `θ` is the conjugation by a unitary. -/
theorem exists_unitary [Nonempty n] :
    ∃ u : Matrix n n ℂ, u ∈ unitaryGroup n ℂ ∧ ∀ x, θ x = u * x * uᴴ := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hne : θ (single i₀ i₀ 1) ≠ 0 := by
    intro e
    have := h.injective (e.trans (map_zero θ).symm)
    have := congrFun (congrFun this i₀) i₀
    simp at this
  obtain ⟨a, b, hab⟩ : ∃ a b, θ (single i₀ i₀ 1) a b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (Matrix.ext hc)
  set g : Matrix n n ℂ := ∑ i, θ (single i i₀ 1) * single b i 1 with hg
  -- the intertwining on matrix units
  have unitI : ∀ k l, θ (single k l 1) * g = g * single k l 1 := by
    intro k l
    have L : ∀ i, θ (single k l 1) * (θ (single i i₀ 1) * single b i 1) =
        if i = l then θ (single k i₀ 1) * single b l 1 else 0 := by
      intro i
      split_ifs with hi
      · subst hi
        rw [← Matrix.mul_assoc, ← h.map_mul, single_mul_single_same, one_mul]
      · rw [← Matrix.mul_assoc, ← h.map_mul,
          Matrix.single_mul_single_of_ne (h := Ne.symm hi), map_zero, Matrix.zero_mul]
    have Rr : ∀ i, θ (single i i₀ 1) * single b i 1 * single k l 1 =
        if k = i then θ (single k i₀ 1) * single b l 1 else 0 := by
      intro i
      split_ifs with hi
      · subst hi
        rw [Matrix.mul_assoc, single_mul_single_same, one_mul]
      · rw [Matrix.mul_assoc, Matrix.single_mul_single_of_ne (h := Ne.symm hi),
          Matrix.mul_zero]
    rw [hg, Finset.mul_sum, Finset.sum_mul]
    simp_rw [L, Rr]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have unitC : ∀ k l (c : ℂ), θ (single k l c) * g = g * single k l c := by
    intro k l c
    have e : single k l c = c • single k l (1 : ℂ) := by rw [smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, mul_smul_comm, unitI]
  have inter : ∀ x, θ x * g = g * x := by
    intro x
    conv_lhs => rw [matrix_eq_sum_single x]
    conv_rhs => rw [matrix_eq_sum_single x]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [unitC]
  have inter' : ∀ x, gᴴ * θ x = x * gᴴ := by
    intro x
    have e := congrArg conjTranspose (inter xᴴ)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.map_conjTranspose,
      conjTranspose_conjTranspose] at e
  -- `gᴴ g` is central
  have central : ∀ x, (gᴴ * g) * x = x * (gᴴ * g) := by
    intro x
    rw [Matrix.mul_assoc, ← inter, ← Matrix.mul_assoc, inter', Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := gᴴ * g)
    (fun i j _ => (central (single i j 1)).symm)
  -- the entry `(gᴴ g)_{i₀ i₀}` is a positive real
  have hga : g a i₀ = θ (single i₀ i₀ 1) a b := by
    rw [hg, Matrix.sum_apply, Finset.sum_eq_single i₀]
    · simp [Matrix.mul_apply, single_apply]
    · intro i _ hi
      simp [Matrix.mul_apply, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  set s : ℝ := ∑ k, ‖g k i₀‖ ^ 2 with hs
  have hspos : 0 < s := by
    rw [hs]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => ‖g k i₀‖ ^ 2)
      (fun k _ => by positivity) (Finset.mem_univ a))
    have : g a i₀ ≠ 0 := by rw [hga]; exact hab
    positivity
  have hcs : c = (s : ℂ) := by
    have e := congrFun (congrFun hc i₀) i₀
    simp only [scalar_apply, diagonal_apply_eq] at e
    rw [e, Matrix.mul_apply, hs]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  have hgg : gᴴ * g = (s : ℂ) • 1 := by
    rw [← hc, hcs]
    ext i j
    simp [scalar_apply, diagonal_apply, Matrix.one_apply]
  set r : ℂ := (((Real.sqrt s)⁻¹ : ℝ) : ℂ) with hr
  have hrr : star r * r * (s : ℂ) = 1 := by
    rw [hr, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hspos.le, inv_mul_cancel₀ hspos.ne', Complex.ofReal_one]
  have hr0 : r ≠ 0 := by
    rw [hr]; exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr hspos).ne'
  refine ⟨r • g, ?_, ?_⟩
  · have hu : star (r • g) * (r • g) = 1 := by
      rw [star_smul, star_eq_conjTranspose, smul_mul_smul_comm, hgg, smul_smul, hrr, one_smul]
    exact (mem_unitaryGroup_iff').mpr hu
  · intro x
    have hu : (r • g) * star (r • g) = 1 := by
      have hu' : star (r • g) * (r • g) = 1 := by
        rw [star_smul, star_eq_conjTranspose, smul_mul_smul_comm, hgg, smul_smul, hrr, one_smul]
      exact mul_eq_one_comm.mp hu'
    rw [← star_eq_conjTranspose]
    have e : θ x * (r • g) = (r • g) * x := by rw [mul_smul_comm, inter, smul_mul_assoc]
    calc θ x = θ x * ((r • g) * star (r • g)) := by rw [hu, Matrix.mul_one]
      _ = (θ x * (r • g)) * star (r • g) := by rw [Matrix.mul_assoc]
      _ = (r • g) * x * star (r • g) := by rw [e]

/-- `θ` is the conjugation by a self-adjoint unitary involution. -/
theorem exists_involution [Nonempty n] :
    ∃ γ₀ : Matrix n n ℂ, γ₀ * γ₀ = 1 ∧ γ₀ᴴ = γ₀ ∧ ∀ x, θ x = γ₀ * x * γ₀ := by
  obtain ⟨u, hu, hθ⟩ := h.exists_unitary
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hu1 : uᴴ * u = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp hu
  have hu2 : u * uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff).mp hu
  set v := u * u with hv
  have hvv : vᴴ * v = 1 := by
    rw [hv, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ u u, hu1, Matrix.one_mul, hu1]
  have hvx : ∀ x, v * x * vᴴ = x := by
    intro x
    have := h.invol x
    rw [hθ, hθ] at this
    rw [hv, conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using this
  have central : ∀ x, v * x = x * v := by
    intro x
    calc v * x = v * x * (vᴴ * v) := by rw [hvv, Matrix.mul_one]
      _ = (v * x * vᴴ) * v := by simp only [Matrix.mul_assoc]
      _ = x * v := by rw [hvx]
  obtain ⟨l, hl⟩ := mem_range_scalar_of_commute_single (M := v)
    (fun i j _ => (central (single i j 1)).symm)
  have hvl : v = l • 1 := by
    rw [← hl]; ext i j; simp [scalar_apply, diagonal_apply, Matrix.one_apply]
  have hll : star l * l = 1 := by
    have e := congrFun (congrFun hvv i₀) i₀
    rw [hvl, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul] at e
    simpa using e
  have hnl : ‖l‖ = 1 := by
    have e : (‖l‖ : ℂ) ^ 2 = 1 := by rw [← Complex.conj_mul', ← Complex.star_def, hll]
    have e' : ‖l‖ ^ 2 = 1 := by exact_mod_cast e
    nlinarith [norm_nonneg l, sq_nonneg (‖l‖ - 1)]
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq l (n := 2) (by norm_num)
  have hnμ : ‖μ‖ = 1 := by
    have : ‖μ‖ ^ 2 = 1 := by rw [← norm_pow, hμ, hnl]
    nlinarith [norm_nonneg μ, sq_nonneg (‖μ‖ - 1)]
  have hμμ : star μ * μ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnμ]; norm_num
  have hμ0 : μ ≠ 0 := by
    intro e; rw [e, norm_zero] at hnμ; exact zero_ne_one hnμ
  have hsμ : star μ = μ⁻¹ := eq_inv_of_mul_eq_one_left hμμ
  set γ₀ := μ⁻¹ • u with hγ
  have hγγ : γ₀ * γ₀ = 1 := by
    rw [hγ, smul_mul_smul_comm, ← hv, hvl, smul_smul, ← hμ, pow_two, ← mul_inv,
      inv_mul_cancel₀ (mul_ne_zero hμ0 hμ0), one_smul]
  have hγh : γ₀ᴴ * γ₀ = 1 := by
    rw [hγ, conjTranspose_smul, smul_mul_smul_comm, hu1, star_inv₀, hsμ, inv_inv,
      mul_inv_cancel₀ hμ0, one_smul]
  have hγs : γ₀ᴴ = γ₀ := by
    calc γ₀ᴴ = γ₀ᴴ * (γ₀ * γ₀) := by rw [hγγ, Matrix.mul_one]
      _ = γ₀ := by rw [← Matrix.mul_assoc, hγh, Matrix.one_mul]
  refine ⟨γ₀, hγγ, hγs, fun x => ?_⟩
  have hu' : u = μ • γ₀ := by rw [hγ, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  have huh : uᴴ = μ⁻¹ • γ₀ := by
    rw [hu', conjTranspose_smul, hγs, hsμ]
  rw [hθ, huh, hu', smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hμ0,
    one_smul]

end InvolutionData

/-- **An involutive Hilbert–Schmidt-unitary automorphism of `Matrix n n ℂ` is a diagonal grading in
unitary coordinates**: `θ x = (U Γ Uᴴ) x (U Γ Uᴴ)` with `Γ = gradingOp par`. -/
theorem exists_unitary_gradingOp_of_involution {θ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : InvolutionData θ) :
    ∃ U : Matrix n n ℂ, U ∈ unitaryGroup n ℂ ∧ ∃ par : n → ZMod 2,
      ∀ x, θ x = U * gradingOp par * Uᴴ * x * (U * gradingOp par * Uᴴ) := by
  cases isEmpty_or_nonempty n
  · exact ⟨1, one_mem _, 0, fun x => Subsingleton.elim _ _⟩
  obtain ⟨γ₀, hγγ, hγs, hθ⟩ := h.exists_involution
  have hA : γ₀.IsHermitian := hγs
  set W : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hW
  have hWu : W ∈ unitaryGroup n ℂ := hA.eigenvectorUnitary.2
  set e : n → ℂ := RCLike.ofReal ∘ hA.eigenvalues with he
  have hspec : γ₀ = W * diagonal e * Wᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hW1 : Wᴴ * W = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp hWu
  have hde : diagonal e * diagonal e = 1 := by
    have : Wᴴ * (γ₀ * γ₀) * W = diagonal e * diagonal e := by
      rw [hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, hW1,
        Matrix.one_mul, Matrix.mul_one]
    rw [← this, hγγ, Matrix.mul_one, hW1]
  have hsq : ∀ i, e i * e i = 1 := by
    intro i
    have := congrFun (congrFun hde i) i
    simpa [diagonal_mul_diagonal] using this
  refine ⟨W, hWu, fun i => if e i = 1 then 0 else 1, fun x => ?_⟩
  have hdg : gradingOp (fun i => if e i = 1 then 0 else 1) = diagonal e := by
    unfold gradingOp
    congr 1
    funext i
    by_cases hi : e i = 1
    · simp [hi, sgn_zero]
    · simp only [hi, ite_false, sgn_one]
      rcases mul_self_eq_one_iff.mp (hsq i) with h1 | h1
      · exact absurd h1 hi
      · exact h1.symm
  rw [hdg, ← hspec, hθ]

/-! ### The copairing of the matrix units is invariant under unitary conjugation -/

section Copairing

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- A matrix `A` times the matrix unit `single j i 1` is the sum over `k` of `A k j • single k i
    1`. -/
theorem mul_single_eq_sum (A : Matrix n n ℂ) (j i : n) :
    A * single j i 1 = ∑ k, A k j • single k i (1 : ℂ) := by
  ext a b
  simp [Matrix.mul_apply, single_apply, Matrix.sum_apply, ite_and]

end Copairing

end SymPlGH.Algebra.Super
