module

public import SymPlGH.Core.ComplexBlockOrthogonality

/-!
# From Hermitian block orthogonality to phase cancellation

On a magnitude block, normalize both purified rows at the same
anchor. Their first normalized row has unit-modulus entries. The
second normalized row is the first multiplied by relative phases.
Hermitian block orthogonality then says exactly that the relative
phases sum to zero. This is the local calculation in Liu–Meng,
arXiv:2608.14845, Theorem 8.4.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators

/-- A complex root of unity is unitary for the Hermitian product. -/
theorem complex_mul_star_self_eq_one_of_pow_eq_one
    (value : ℂ) (order : ℕ)
    (horder : 0 < order)
    (hpow : value ^ order = 1) :
    value * star value = 1 := by
  have hnorm : ‖value‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow horder.ne'
  simpa [hnorm] using Complex.mul_conj' value

/-- If all ratios to an anchor are killed by one exponent, the
powered row is constant on that block. -/
theorem row_power_constant_of_anchor_ratios
    {F ι : Type*} [Field F]
    (block : Finset ι) (row : ι → F)
    (anchor : ι) (hanchor : row anchor ≠ 0)
    (order : ℕ)
    (hratios : ∀ i ∈ block,
      (row i / row anchor) ^ order = 1) :
    ∀ i ∈ block,
      row i ^ order = row anchor ^ order := by
  intro i hi
  have h := hratios i hi
  rw [div_pow] at h
  exact (div_eq_one_iff_eq
    (pow_ne_zero order hanchor)).mp h

/-- Hermitian orthogonality of two normalized rows becomes a zero
sum of relative phases when the first row is unitary and the second
is its pointwise phase multiple. -/
theorem phase_sum_zero_of_hermitian_block_orthogonality
    {ι : Type*} (block : Finset ι)
    (first second phase : ι → ℂ)
    (hunitary : ∀ i ∈ block,
      first i * star (first i) = 1)
    (hsecond : ∀ i ∈ block,
      second i = phase i * first i)
    (horth : (∑ i ∈ block,
      first i * star (second i)) = 0) :
    (∑ i ∈ block, phase i) = 0 := by
  have hterm (i : ι) (hi : i ∈ block) :
      first i * star (second i) = star (phase i) := by
    rw [hsecond i hi, star_mul]
    calc
      first i * (star (first i) * star (phase i)) =
          (first i * star (first i)) * star (phase i) := by ring
      _ = star (phase i) := by rw [hunitary i hi, one_mul]
  have hsum : (∑ i ∈ block, star (phase i)) = 0 := by
    rw [← horth]
    apply Finset.sum_congr rfl
    intro i hi
    exact (hterm i hi).symm
  have hstar := congrArg star hsum
  simpa only [star_sum, star_star, star_zero] using hstar

/-- Root-of-unity ratios on one block provide the unitary premise of
the Hermitian phase-cancellation theorem. -/
theorem phase_sum_zero_of_root_hermitian_block_orthogonality
    {ι : Type*} (block : Finset ι)
    (first second phase : ι → ℂ)
    (order : ℕ) (horder : 0 < order)
    (hroot : ∀ i ∈ block, first i ^ order = 1)
    (hsecond : ∀ i ∈ block,
      second i = phase i * first i)
    (horth : (∑ i ∈ block,
      first i * star (second i)) = 0) :
    (∑ i ∈ block, phase i) = 0 := by
  apply phase_sum_zero_of_hermitian_block_orthogonality
    block first second phase
  · intro i hi
    exact complex_mul_star_self_eq_one_of_pow_eq_one
      (first i) order horder (hroot i hi)
  · exact hsecond
  · exact horth

/-- The root-covariant Hermitian block equation in the complex
embedding gives cancellation of the source-field relative phases.
The ratios are normalized at one anchor in the common support. -/
theorem relative_phase_sum_zero_of_embedded_block_orthogonality
    {K ι : Type*} [Field K]
    (embedding : K →+* ℂ)
    (block : Finset ι)
    (first second : ι → K)
    (anchor : ι)
    (hfirstAnchor : first anchor ≠ 0)
    (hsecondAnchor : second anchor ≠ 0)
    (hfirst : ∀ i ∈ block, first i ≠ 0)
    (order : ℕ) (horder : 0 < order)
    (hroot : ∀ i ∈ block,
      (first i / first anchor) ^ order = 1)
    (horth : (∑ i ∈ block,
      embedding (first i / first anchor) *
        star (embedding (second i / second anchor))) = 0) :
    (∑ i ∈ block,
      (second i / first i) /
        (second anchor / first anchor)) = 0 := by
  let phase : ι → K := fun i =>
    (second i / first i) /
      (second anchor / first anchor)
  have hratio (i : ι) (hi : i ∈ block) :
      second i / second anchor =
        phase i * (first i / first anchor) := by
    dsimp [phase]
    field_simp [hfirst i hi, hfirstAnchor, hsecondAnchor]
  have hsecondComplex (i : ι) (hi : i ∈ block) :
      embedding (second i / second anchor) =
        embedding (phase i) *
          embedding (first i / first anchor) := by
    rw [hratio i hi, map_mul]
  have hrootComplex (i : ι) (hi : i ∈ block) :
      embedding (first i / first anchor) ^ order = 1 := by
    rw [← map_pow, hroot i hi, map_one]
  have hsumComplex :=
    phase_sum_zero_of_root_hermitian_block_orthogonality
      block
      (fun i => embedding (first i / first anchor))
      (fun i => embedding (second i / second anchor))
      (fun i => embedding (phase i))
      order horder hrootComplex hsecondComplex horth
  have hsumMap :
      embedding (∑ i ∈ block, phase i) = 0 := by
    simpa only [map_sum] using hsumComplex
  have hsum : (∑ i ∈ block, phase i) = 0 := by
    exact embedding.injective (by simpa using hsumMap)
  exact hsum

/-- A rooted Hermitian equation is equivalent to the corresponding
unnormalized block equation when both anchor entries are nonzero. -/
theorem hermitian_block_zero_of_rooted
    {K ι : Type*} [Field K]
    (embedding : K →+* ℂ)
    (block : Finset ι)
    (first second : ι → K)
    (anchor : ι)
    (hfirstAnchor : first anchor ≠ 0)
    (hsecondAnchor : second anchor ≠ 0)
    (hrooted : (∑ i ∈ block,
      embedding (first i / first anchor) *
        star (embedding (second i / second anchor))) = 0) :
    (∑ i ∈ block,
      embedding (first i) *
        star (embedding (second i))) = 0 := by
  let factor : ℂ := embedding (first anchor) *
    star (embedding (second anchor))
  have hterm (i : ι) :
      embedding (first i) * star (embedding (second i)) =
        factor *
          (embedding (first i / first anchor) *
            star (embedding (second i / second anchor))) := by
    have hfirst : first i =
        first anchor * (first i / first anchor) := by
      field_simp [hfirstAnchor]
    have hsecond : second i =
        second anchor * (second i / second anchor) := by
      field_simp [hsecondAnchor]
    conv_lhs =>
      rw [hfirst, hsecond, map_mul, map_mul, star_mul]
    dsimp [factor]
    ring
  calc
    (∑ i ∈ block,
        embedding (first i) *
          star (embedding (second i))) =
        factor *
          (∑ i ∈ block,
            embedding (first i / first anchor) *
              star (embedding (second i / second anchor))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact hterm i
    _ = 0 := by rw [hrooted, mul_zero]

/-- The local relative phases normalized at a block anchor differ
from globally normalized phases by one nonzero scalar. Hence the
intrinsic Hermitian block equation cancels the global phase sum too. -/
theorem global_phase_sum_zero_of_embedded_block_orthogonality
    {K ι : Type*} [Field K]
    (embedding : K →+* ℂ)
    (block : Finset ι)
    (first second phase : ι → K)
    (scalar : K)
    (anchor : ι) (hanchor : anchor ∈ block)
    (hscalar : scalar ≠ 0)
    (hfirst : ∀ i ∈ block, first i ≠ 0)
    (hphaseAnchor : phase anchor ≠ 0)
    (hsecond : ∀ i ∈ block,
      second i = scalar * phase i * first i)
    (order : ℕ) (horder : 0 < order)
    (hroot : ∀ i ∈ block,
      (first i / first anchor) ^ order = 1)
    (horth : (∑ i ∈ block,
      embedding (first i / first anchor) *
        star (embedding (second i / second anchor))) = 0) :
    (∑ i ∈ block, phase i) = 0 := by
  have hfirstAnchor : first anchor ≠ 0 := hfirst anchor hanchor
  have hsecondAnchor : second anchor ≠ 0 := by
    rw [hsecond anchor hanchor]
    exact mul_ne_zero (mul_ne_zero hscalar hphaseAnchor)
      hfirstAnchor
  have hlocal :=
    relative_phase_sum_zero_of_embedded_block_orthogonality
      embedding block first second anchor
      hfirstAnchor hsecondAnchor hfirst
      order horder hroot horth
  have hphaseEq (i : ι) (hi : i ∈ block) :
      (second i / first i) /
          (second anchor / first anchor) =
        phase i / phase anchor := by
    rw [hsecond i hi, hsecond anchor hanchor]
    field_simp [hscalar, hphaseAnchor,
      hfirst i hi, hfirstAnchor]
  have hsumDiv :
      (∑ i ∈ block, phase i / phase anchor) = 0 := by
    calc
      (∑ i ∈ block, phase i / phase anchor) =
          ∑ i ∈ block,
            (second i / first i) /
              (second anchor / first anchor) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hphaseEq i hi).symm
      _ = 0 := hlocal
  have hsumEq :
      (∑ i ∈ block, phase i) =
        phase anchor *
          (∑ i ∈ block, phase i / phase anchor) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hphaseAnchor]
  rw [hsumEq, hsumDiv, mul_zero]

end SymPlGH
