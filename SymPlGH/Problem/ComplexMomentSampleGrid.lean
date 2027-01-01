module

public import SymPlGH.Problem.CoherentMonomialSamples
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Exact rational grids avoiding the moment roots

Adjoining the imaginary unit lets one fixed field realize a product
of two infinite rational sets in the unit disc. Omitting the real
parts of the finitely many roots makes every diagonal moment nonzero
on the entire product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

private def smallRationalSample (n : ℕ) : ℝ :=
  coherentRealSample n / 2

private theorem smallRationalSample_infinite : (Set.range smallRationalSample).Infinite := by
  apply Set.infinite_range_of_injective
  intro m n h
  apply coherentRealSample_injective
  unfold smallRationalSample at h
  linarith

private theorem smallRationalSample_bounds {x : ℝ} (sample : x ∈ Set.range smallRationalSample) :
    0 < x ∧ x < 1 / 2 := by
  obtain ⟨n, rfl⟩ := sample
  have sample := Set.mem_range_self (f := coherentRealSample) n
  unfold smallRationalSample
  constructor
  · linarith [coherentRealSample_pos sample]
  · linarith [coherentRealSample_lt_one sample]

private theorem exists_smallRationalSample_field
    {K : Type} [Field K] [CharZero K] (embed : K →+* ℂ) {x : ℝ}
    (inRange : x ∈ Set.range smallRationalSample) : ∃ k : K, embed k = (x : ℂ) := by
  obtain ⟨n, rfl⟩ := inRange
  refine ⟨(coherentSampleUnit K (coherentRealSample n) : K) / 2, ?_⟩
  rw [map_div₀, coherentSampleUnit_real embed (Set.mem_range_self _), map_ofNat]
  simp only [smallRationalSample, Complex.ofReal_div, Complex.ofReal_ofNat]

/-- A grid of exact samples in one field avoids all roots of a finite
collection of nonzero moment polynomials. -/
theorem exists_exactComplexGrid_avoiding_roots
    {I K : Type} [Fintype I] [Field K] [CharZero K] (embed : K →+* ℂ)
    (imaginary : K) (iRead : embed imaginary = Complex.I)
    (p : I → Polynomial ℂ) (nonzero : ∀ i, p i ≠ 0) :
    ∃ re im : Set ℝ, re.Infinite ∧ im.Infinite ∧
      ∀ x ∈ re, ∀ y ∈ im, ∃ k : K,
        embed k = (x : ℂ) + Complex.I * (y : ℂ) ∧
        (0 < Complex.normSq (embed k) ∧ Complex.normSq (embed k) < 1) ∧
        ∀ i, (p i).eval (embed k) ≠ 0 := by
  let bad := ⋃ i, {z : ℂ | (p i).IsRoot z}
  have finite : bad.Finite := Set.finite_iUnion (fun i => Polynomial.finite_setOfPred_isRoot (nonzero i))
  let re := Set.range smallRationalSample \ (Complex.re '' bad)
  let im := Set.range smallRationalSample
  refine ⟨re, im, smallRationalSample_infinite.sdiff (finite.image Complex.re),
    smallRationalSample_infinite, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha⟩ := exists_smallRationalSample_field embed hx.1
  obtain ⟨b, hb⟩ := exists_smallRationalSample_field embed hy
  let k := a + imaginary * b
  have read : embed k = (x : ℂ) + Complex.I * (y : ℂ) := by
    simp only [k, map_add, map_mul, iRead, ha, hb]
  refine ⟨k, read, ?_, fun i hz => ?_⟩
  · obtain ⟨xpos, xlt⟩ := smallRationalSample_bounds hx.1
    obtain ⟨ypos, ylt⟩ := smallRationalSample_bounds hy
    have norm : Complex.normSq (embed k) = x * x + y * y := by
      rw [read, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm]
    constructor
    · positivity
    · nlinarith [mul_pos xpos (sub_pos.mpr xlt), mul_pos ypos (sub_pos.mpr ylt)]
  · apply hx.2
    refine ⟨embed k, Set.mem_iUnion.mpr ⟨i, hz⟩, ?_⟩
    simp [read, Complex.mul_re]

end SymPlGH.TwoSorted
