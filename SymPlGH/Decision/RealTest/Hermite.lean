module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import SymPlGH.Decision.RealTest.Sylvester
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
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
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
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
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.WithTopology

/-!
# Hermite's signature theorem (Section 45, the trace form)

For a monic polynomial `Q` of degree `n` and a polynomial `b`, the trace form of
`b` on `R[X]/(Q)` has, in the power basis `1, X, …, X^(n-1)`, the matrix
`hermiteMatrix n Q b` with entries `Tr(M_{b X^(i+j)})`.  Here `traceMul n Q f`
is the trace of multiplication by `f` written in that basis:
`∑_{l<n} coeff_l ((X^l f) mod Q)`.

* `traceMul_eq_sum_roots`: over a field, if `Q` has `n` distinct roots `s`,
  then `Tr(M_f) = ∑_{r ∈ s} f(r)`.  This is the Chinese remainder theorem
  `K[X]/(Q) ≅ ∏_{r∈s} K` in coordinates (the Vandermonde matrix conjugates the
  multiplication matrix to the diagonal matrix of values).
* `hermite_sum_sq`: for real square-free `Q`, the real quadratic form
  `u ↦ uᵀ H u` is a weighted sum of `n` squares of independent linear forms,
  one for each real root `r` with weight `b(r)`, and two for each pair of
  complex roots with weights `2, -2` (or `0, 0` when `b` vanishes there): the
  complex factor contributes `2 Re((w φ)^2)` with `w² = b(z)`.
* `hermite_signSum`: Hermite's theorem.  For every congruence diagonalization
  `H = Pᵀ diag(d) P` with `P` invertible, `∑ sign dₖ = ∑_{real roots r} sign b(r)`.

All statements carry the degree `n` and monicity as explicit hypotheses.

Reference: Section 45, sentences about real numbers.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial Finset Matrix

section Trace

variable {R : Type*} [CommRing R]

/-- Trace of multiplication by `f` on `R[X]/(Q)` in the power basis
`1, X, …, X^(n-1)`, where `n` is the degree of the monic `Q`.
See Lemma 17.29. -/
noncomputable def traceMul (n : ℕ) (Q f : R[X]) : R :=
  ∑ l ∈ range n, ((X ^ l * f) %ₘ Q).coeff l

/-- The matrix of the trace form `(u, v) ↦ Tr(M_{b u v})` on `R[X]/(Q)` in the
power basis.  See Lemma 17.29. -/
noncomputable def hermiteMatrix (n : ℕ) (Q b : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => traceMul n Q (b * X ^ ((i : ℕ) + j))

/-- The trace commutes with ring homomorphisms for monic moduli. -/
theorem traceMul_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (Q f : R[X])
    (hQ : Q.Monic) : φ (traceMul n Q f) = traceMul n (Q.map φ) (f.map φ) := by
  simp only [traceMul, map_sum, ← coeff_map, Polynomial.map_modByMonic φ hQ,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- For monic `Q`, ring maps commute with the entries of the Hermite matrix. -/
theorem hermiteMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (Q b : R[X])
    (hQ : Q.Monic) (i j : Fin n) :
    φ (hermiteMatrix n Q b i j) = hermiteMatrix n (Q.map φ) (b.map φ) i j := by
  simp [hermiteMatrix, traceMul_map φ n _ _ hQ, Polynomial.map_mul, Polynomial.map_pow]

end Trace

section TraceRoots

variable {K : Type*} [Field K]

/-- Trace of multiplication on `K[X]/(Q)` for `Q` with `n` distinct roots `s`:
`Tr(M_f) = ∑_{r ∈ s} f(r)`.  This is the Chinese remainder decomposition of the
square-free algebra into the product of its residue fields `K[X]/(X - r)`.
See Lemma 17.29. -/
theorem traceMul_eq_sum_roots (n : ℕ) (Q f : K[X]) (hQ : Q.Monic) (hn : Q.natDegree = n)
    (s : Finset K) (hs : s.card = n) (hroot : ∀ r ∈ s, Q.eval r = 0) :
    traceMul n Q f = ∑ r ∈ s, f.eval r := by
  classical
  let e : Fin n ≃ s := (s.equivFin.trans (finCongr hs)).symm
  let v : Fin n → K := fun i => (e i : K)
  have hv : Function.Injective v := fun a b h => e.injective (Subtype.ext h)
  let W := Matrix.vandermonde v
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun l m => ((X ^ (m : ℕ) * f) %ₘ Q).coeff l
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => f.eval (v i)
  have hWM : W * M = D * W := by
    ext i m
    have hn0 : 0 < n := Fin.pos m
    have hQ1 : Q ≠ 1 := by
      rintro rfl
      simp at hn
      omega
    have hdeg : ((X ^ (m : ℕ) * f) %ₘ Q).natDegree < n :=
      by have := natDegree_modByMonic_lt (X ^ (m : ℕ) * f) hQ hQ1; omega
    have hval : eval (v i) ((X ^ (m : ℕ) * f) %ₘ Q) = v i ^ (m : ℕ) * f.eval (v i) := by
      rw [modByMonic_eq_sub_mul_div]
      have := hroot _ (e i).2
      simp only [eval_sub, eval_mul, eval_pow, eval_X]
      simp [v, this]
    have hev := eval_eq_sum_range' hdeg (v i)
    rw [hval, ← Fin.sum_univ_eq_sum_range
      (fun l => ((X ^ (m : ℕ) * f) %ₘ Q).coeff l * v i ^ l)] at hev
    simp only [W, M, D, diagonal_mul]
    simp only [Matrix.mul_apply, vandermonde_apply, of_apply]
    rw [mul_comm (eval (v i) f), hev]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hdet : IsUnit W.det := isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 hv)
  have hM : M = W⁻¹ * (D * W) := by
    rw [← hWM, nonsing_inv_mul_cancel_left _ _ hdet]
  have htr : M.trace = D.trace := by
    rw [hM, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
  have h1 : traceMul n Q f = M.trace := by
    simp only [traceMul, Matrix.trace, Matrix.diag, M, of_apply]
    exact (Fin.sum_univ_eq_sum_range (fun l => ((X ^ l * f) %ₘ Q).coeff l) n).symm
  rw [h1, htr, trace_diagonal]
  rw [← Finset.sum_coe_sort s (fun r => f.eval r)]
  exact Equiv.sum_comp e (fun r : s => f.eval (r : K))

end TraceRoots


section RealForm

open Complex ComplexConjugate

/-- Value at `z` of the polynomial with real coefficient vector `u` in the power
basis. -/
noncomputable def evalVec {n : ℕ} (z : ℂ) (u : Fin n → ℝ) : ℂ :=
  ∑ i, (u i : ℂ) * z ^ (i : ℕ)

variable {n : ℕ}

/-- Evaluating coefficient vectors is additive. -/
theorem evalVec_add (z : ℂ) (u v : Fin n → ℝ) :
    evalVec z (u + v) = evalVec z u + evalVec z v := by
  simp [evalVec, add_mul, Finset.sum_add_distrib]

/-- Evaluating coefficient vectors commutes with real scalars. -/
theorem evalVec_smul (z : ℂ) (c : ℝ) (u : Fin n → ℝ) :
    evalVec z (c • u) = (c : ℂ) * evalVec z u := by
  simp [evalVec, Finset.mul_sum, mul_assoc]

/-- The conjugate of the value at `z` is the value at the conjugate. -/
theorem conj_evalVec (z : ℂ) (u : Fin n → ℝ) : conj (evalVec z u) = evalVec (conj z) u := by
  simp [evalVec, map_sum]

/-- At a real point the value of a real coefficient vector is real. -/
theorem evalVec_im_eq_zero {z : ℂ} (hz : z.im = 0) (u : Fin n → ℝ) : (evalVec z u).im = 0 := by
  have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
  rw [this, evalVec]
  rw [show (∑ i : Fin n, (u i : ℂ) * (z.re : ℂ) ^ (i : ℕ)) =
    ((∑ i : Fin n, u i * z.re ^ (i : ℕ) : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_im _

/-- Evaluating a coefficient vector is evaluating its polynomial. -/
theorem evalVec_eq_eval (z : ℂ) (u : Fin n → ℝ) :
    evalVec z u = (∑ i : Fin n, C (u i : ℂ) * X ^ (i : ℕ)).eval z := by
  simp [evalVec, eval_finsetSum]

/-- A conjugation-closed set `s` of `n` complex numbers and a conjugation-equivariant
weight `β` give a real quadratic form `u ↦ Re ∑_{z∈s} β(z) (u(z))²` on coefficient
vectors which is a weighted sum of `n` squares of independent real linear forms.
The sign sum of the weights is `∑_{z ∈ s real} sign β(z)`: each pair of complex
conjugates contributes `2 Re((w u(z))²)` with `w² = β(z)`, of weights `2, -2`, or
zero when `β(z) = 0`.  This is the real/complex factor step of Lemma 17.29. -/
theorem exists_sum_sq_of_conj_closed (s : Finset ℂ) (hs : s.card = n)
    (hconj : ∀ z ∈ s, conj z ∈ s) (β : ℂ → ℂ) (hβ : ∀ z, β (conj z) = conj (β z)) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℝ) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ι → ℝ),
      Fintype.card ι = n ∧ Function.Injective ℓ ∧
      (∀ u, (∑ z ∈ s, β z * evalVec z u ^ 2).re = ∑ k, d k * ℓ u k ^ 2) ∧
      signSum d = ∑ z ∈ s.filter (fun z => z.im = 0),
        ((SignType.sign (β z).re : SignType) : ℤ) := by
  classical
  set sR := s.filter (fun z => z.im = 0) with hsR
  set sP := s.filter (fun z => 0 < z.im) with hsP
  set sN := s.filter (fun z => z.im < 0) with hsN
  -- splitting a sum over `s` into real, upper and lower parts
  have hsplit : ∀ {M : Type} [AddCommMonoid M] (F : ℂ → M),
      ∑ z ∈ s, F z = ∑ z ∈ sR, F z + ∑ z ∈ sP, F z + ∑ z ∈ sN, F z := by
    intro M _ F
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z => z.im = 0),
      ← Finset.sum_filter_add_sum_filter_not (s.filter fun z => ¬ z.im = 0) (fun z => 0 < z.im),
      Finset.filter_filter, Finset.filter_filter, add_assoc]
    congr 2
    · exact Finset.sum_congr (Finset.filter_congr fun z _ => by
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨h.ne', h⟩) fun _ _ => rfl
    · exact Finset.sum_congr (Finset.filter_congr fun z _ => by
        constructor
        · exact fun h => lt_of_le_of_ne (not_lt.1 h.2) h.1
        · exact fun h => ⟨h.ne, h.not_gt⟩) fun _ _ => rfl
  have hNP : ∀ {M : Type} [AddCommMonoid M] (F : ℂ → M),
      ∑ z ∈ sN, F z = ∑ z ∈ sP, F (conj z) := by
    intro M _ F
    refine Finset.sum_nbij' (fun z => conj z) (fun z => conj z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [hsN, hsP, Finset.mem_filter] at hz ⊢
      exact ⟨hconj z hz.1, by simp [hz.2]⟩
    · intro z hz
      simp only [hsN, hsP, Finset.mem_filter] at hz ⊢
      exact ⟨hconj z hz.1, by simp [hz.2]⟩
    · intro z _; simp
    · intro z _; simp
    · intro z _; simp
  have hcard : sR.card + 2 * sP.card = n := by
    have h1 := hsplit (M := ℕ) (fun _ => 1)
    have h2 := hNP (M := ℕ) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1 h2
    omega
  -- square roots of the weights
  have hw : ∀ z, ∃ w : ℂ, w ≠ 0 ∧ (β z ≠ 0 → β z = w * w) := by
    intro z
    by_cases h : β z = 0
    · exact ⟨1, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (β z)
      refine ⟨w, ?_, fun _ => hw⟩
      rintro rfl
      exact h (by simpa using hw)
  choose w hw0 hwsq using hw
  let ι : Type := {z // z ∈ sR} ⊕ ({z // z ∈ sP} × Bool)
  let d : ι → ℝ := Sum.elim (fun r => (β r).re)
    (fun p => cond p.2 (if β p.1 = 0 then 0 else 2) (if β p.1 = 0 then 0 else -2))
  let L : ι → (Fin n → ℝ) → ℝ := Sum.elim (fun r u => (evalVec (r : ℂ) u).re)
    (fun p u => cond p.2 (w p.1 * evalVec (p.1 : ℂ) u).re (w p.1 * evalVec (p.1 : ℂ) u).im)
  let ℓ : (Fin n → ℝ) →ₗ[ℝ] ι → ℝ :=
    { toFun := fun u k => L k u
      map_add' := by
        intro u v
        funext k
        rcases k with r | ⟨z, _ | _⟩ <;> simp [L, evalVec_add, mul_add] <;> ring
      map_smul' := by
        intro c u
        funext k
        rcases k with r | ⟨z, _ | _⟩ <;>
          simp [L, evalVec_smul] <;> ring }
  refine ⟨ι, inferInstance, d, ℓ, ?_, ?_, ?_, ?_⟩
  · simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    omega
  · -- injectivity: all values `u(z)` vanish, so `u = 0`
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hval : ∀ k, L k u = 0 := fun k => congrFun hu k
    have hzero : ∀ z ∈ s, evalVec z u = 0 := by
      have hP' : ∀ z ∈ sP, evalVec z u = 0 := by
        intro z hz
        have h1 := hval (Sum.inr (⟨z, hz⟩, true))
        have h2 := hval (Sum.inr (⟨z, hz⟩, false))
        simp only [L, Sum.elim_inr, Bool.cond_true, Bool.cond_false] at h1 h2
        have : w z * evalVec z u = 0 := Complex.ext (by simpa using h1) (by simpa using h2)
        exact (mul_eq_zero.1 this).resolve_left (hw0 z)
      intro z hz
      rcases lt_trichotomy z.im 0 with h | h | h
      · have hc : conj z ∈ sP := by
          simp only [hsP, Finset.mem_filter]; exact ⟨hconj z hz, by simp [h]⟩
        have := hP' _ hc
        rw [← conj_evalVec] at this
        simpa using this
      · have hr : z ∈ sR := by simp only [hsR, Finset.mem_filter]; exact ⟨hz, h⟩
        have h1 := hval (Sum.inl ⟨z, hr⟩)
        simp only [L, Sum.elim_inl] at h1
        exact Complex.ext (by simpa using h1) (by simpa using evalVec_im_eq_zero h u)
      · exact hP' z (by simp only [hsP, Finset.mem_filter]; exact ⟨hz, h⟩)
    set U : ℂ[X] := ∑ i : Fin n, C (u i : ℂ) * X ^ (i : ℕ) with hU
    have hU0 : U = 0 := by
      by_contra hne
      have hdeg : U.natDegree < s.card := by
        rw [hs, natDegree_lt_iff_degree_lt hne]
        exact degree_sum_fin_lt _
      exact hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' U s
        (fun z hz => by rw [← evalVec_eq_eval]; exact hzero z hz) hdeg)
    funext i
    have hc := congrArg (fun p : ℂ[X] => p.coeff i) hU0
    simp only [hU, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Fin.val_inj, Ne.symm hj])
      (by simp)] at hc
    simpa using hc
  · intro u
    rw [Complex.re_sum, hsplit, hNP]
    have hpair : ∀ z ∈ sP, (β (conj z) * evalVec (conj z) u ^ 2).re =
        (β z * evalVec z u ^ 2).re := by
      intro z _
      rw [hβ, ← conj_evalVec, ← map_pow, ← map_mul, Complex.conj_re]
    rw [Finset.sum_congr rfl hpair]
    simp only [ι, d, ℓ, LinearMap.coe_mk, AddHom.coe_mk, L, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true,
      Bool.cond_false]
    rw [Finset.sum_coe_sort sR (fun r => (β r).re * (evalVec r u).re ^ 2),
      Finset.sum_coe_sort sP (fun z => (if β z = 0 then (0 : ℝ) else 2) *
        (w z * evalVec z u).re ^ 2 + (if β z = 0 then 0 else -2) * (w z * evalVec z u).im ^ 2)]
    rw [add_assoc, ← two_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrim : r.im = 0 := (Finset.mem_filter.1 hr).2
      have hcr : conj r = r := Complex.ext (by simp) (by simp [hrim])
      have hβim : (β r).im = 0 := by
        have := hβ r
        rw [hcr] at this
        have h2 := congrArg Complex.im this
        simp at h2
        linarith
      have hφ := evalVec_im_eq_zero hrim u
      simp [sq, Complex.mul_re, Complex.mul_im, hβim, hφ]
    · refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hb : β z = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        rw [hwsq z hb]
        simp only [sq, Complex.mul_re, Complex.mul_im]
        ring
  · simp only [signSum, ι, d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    rw [Finset.sum_coe_sort sR (fun r => ((SignType.sign (β r).re : SignType) : ℤ))]
    have : ∀ z : {z // z ∈ sP},
        ((SignType.sign (if β z = 0 then (0 : ℝ) else 2) : SignType) : ℤ) +
        ((SignType.sign (if β z = 0 then (0 : ℝ) else -2) : SignType) : ℤ) = 0 := by
      intro z
      by_cases hb : β z = 0 <;> simp [hb]
    simp [this]

end RealForm

section HermiteTheorem

open Complex ComplexConjugate

/-- Real polynomials commute with complex conjugation. -/
theorem eval_conj_map (p : ℝ[X]) (z : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval (conj z) = conj ((p.map (algebraMap ℝ ℂ)).eval z) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [coeff_map]

/-- A real polynomial at a real point gives the same value over the complex numbers. -/
theorem eval_ofReal_map (p : ℝ[X]) (r : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((p.eval r : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) r

/-- The trace form of `b` on `ℝ[X]/(Q)`, evaluated at the coefficient vector `u`,
is `∑_{z} b(z) u(z)²` over the distinct complex roots of `Q`.  See Lemma 17.29. -/
theorem hermite_quadForm (n : ℕ) (Q b : ℝ[X]) (hQ : Q.Monic) (hn : Q.natDegree = n)
    (hsep : (Q.map (algebraMap ℝ ℂ)).roots.Nodup) (u : Fin n → ℝ) :
    ((u ⬝ᵥ (hermiteMatrix n Q b *ᵥ u) : ℝ) : ℂ) =
      ∑ z ∈ (Q.map (algebraMap ℝ ℂ)).roots.toFinset,
        (b.map (algebraMap ℝ ℂ)).eval z * evalVec z u ^ 2 := by
  classical
  set s := (Q.map (algebraMap ℝ ℂ)).roots.toFinset with hs_def
  have hcard : s.card = n := by
    rw [hs_def, Multiset.toFinset_card_of_nodup hsep, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map, hn]
  have hroot : ∀ z ∈ s, (Q.map (algebraMap ℝ ℂ)).eval z = 0 := fun z hz =>
    (mem_roots (hQ.map _).ne_zero).1 (Multiset.mem_toFinset.1 hz)
  have hentry : ∀ i j : Fin n, ((hermiteMatrix n Q b i j : ℝ) : ℂ) =
      ∑ z ∈ s, (b.map (algebraMap ℝ ℂ)).eval z * z ^ ((i : ℕ) + j) := by
    intro i j
    rw [show ((hermiteMatrix n Q b i j : ℝ) : ℂ) = algebraMap ℝ ℂ (hermiteMatrix n Q b i j)
      from rfl, hermiteMatrix_map _ n Q b hQ]
    simp only [hermiteMatrix, of_apply]
    rw [traceMul_eq_sum_roots n _ _ (hQ.map _) (by rw [natDegree_map, hn]) s hcard hroot]
    simp [eval_mul]
  simp only [dotProduct, mulVec, ofReal_sum, ofReal_mul, hentry, evalVec, sq,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pow_add]
  ring

/-- **Hermite's signature theorem** (Lemma 17.29).  Let `Q` be a monic real
polynomial of degree `n` whose complex roots are distinct, and `b` a real
polynomial.  For every congruence diagonalization `H = Pᵀ diag(d) P` of the trace
form matrix `H = hermiteMatrix n Q b` with `P` invertible,
`∑ₖ sign dₖ = ∑_{r real root of Q} sign b(r)`. -/
theorem hermite_signSum (n : ℕ) (Q b : ℝ[X]) (hQ : Q.Monic) (hn : Q.natDegree = n)
    (hsep : (Q.map (algebraMap ℝ ℂ)).roots.Nodup)
    (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (hP : IsUnit P.det)
    (hH : hermiteMatrix n Q b = Pᵀ * Matrix.diagonal d * P) :
    signSum d = ∑ r ∈ Q.roots.toFinset, ((SignType.sign (b.eval r) : SignType) : ℤ) := by
  classical
  set s := (Q.map (algebraMap ℝ ℂ)).roots.toFinset with hs_def
  have hQ0 : Q.map (algebraMap ℝ ℂ) ≠ 0 := (hQ.map _).ne_zero
  have hcard : s.card = n := by
    rw [hs_def, Multiset.toFinset_card_of_nodup hsep, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map, hn]
  have hconj : ∀ z ∈ s, conj z ∈ s := by
    intro z hz
    rw [hs_def, Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def] at hz ⊢
    rw [eval_conj_map]
    simp [hz]
  obtain ⟨ι, _, d', ℓ, hι, hℓ, hq, hsig⟩ := exists_sum_sq_of_conj_closed s hcard hconj
    (fun z => (b.map (algebraMap ℝ ℂ)).eval z) (fun z => eval_conj_map b z)
  have hm : Function.Injective (Matrix.mulVecLin P) :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det P).2 hP)
  have key := signSum_eq_of_sum_sq (V := Fin n → ℝ)
    (fun u => u ⬝ᵥ (hermiteMatrix n Q b *ᵥ u)) d' d ℓ (Matrix.mulVecLin P) hℓ hm
    (by simp [hι]) (by simp)
    (fun u => by
      rw [← hq u, ← hermite_quadForm n Q b hQ hn hsep u, Complex.ofReal_re])
    (fun u => by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.mulVecLin_apply, sq]
      exact Finset.sum_congr rfl fun k _ => by ring)
  rw [← key, hsig]
  refine Finset.sum_nbij' (fun z => z.re) (fun r => (r : ℂ)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter, hs_def, Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def] at hz
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz.2])
    rw [hzr, eval_ofReal_map] at hz
    rw [Multiset.mem_toFinset, mem_roots hQ.ne_zero, IsRoot.def]
    exact_mod_cast hz.1
  · intro r hr
    rw [Multiset.mem_toFinset, mem_roots hQ.ne_zero, IsRoot.def] at hr
    rw [Finset.mem_filter, hs_def, Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def,
      eval_ofReal_map, hr]
    simp
  · intro z hz
    exact Complex.ext (by simp) (by simp [(Finset.mem_filter.1 hz).2])
  · intro r _
    simp
  · intro z hz
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [(Finset.mem_filter.1 hz).2])
    conv_lhs => rw [hzr]
    rw [eval_ofReal_map, Complex.ofReal_re]

end HermiteTheorem

end SymPlGH.Decision.RealTest
