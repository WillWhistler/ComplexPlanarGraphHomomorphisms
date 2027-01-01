module

public import SymPlGH.Core.BoundedPowerSumNonvanishing

/-!
# Cancellation of one row-detector block

The independent-row argument in Liu–Meng, arXiv:2608.14845,
Theorem 8.4 reduces each common magnitude block to this field
calculation. The hypotheses record the relative phases and their
sum on the block. Obtaining those hypotheses from jointly purified
Block Orthogonality is separate.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators

/-- On one finite block, a common powered row value, torsion
relative phases and a zero phase sum force the detector contribution
to vanish for every exponent `1 + step * t`. -/
theorem rowDetector_block_sum_zero
    {F ι : Type*} [Field F]
    (block : Finset ι)
    (first second phase : ι → F)
    (scalar commonValue : F)
    (phaseOrder step t : ℕ)
    (hphaseOrder : 0 < phaseOrder)
    (hsecond : ∀ i ∈ block,
      second i = scalar * phase i * first i)
    (hphase : ∀ i ∈ block,
      phase i ^ step = 1)
    (hpower : ∀ i ∈ block,
      first i ^ phaseOrder = commonValue)
    (hcancel : (∑ i ∈ block, phase i) = 0) :
    (∑ i ∈ block,
      first i ^
          ((phaseOrder - 1) * (1 + step * t)) *
        second i ^ (1 + step * t)) = 0 := by
  let exponent := 1 + step * t
  have horder : phaseOrder - 1 + 1 = phaseOrder :=
    Nat.sub_add_cancel hphaseOrder
  have hexponent :
      (phaseOrder - 1) * exponent + exponent =
        phaseOrder * exponent := by
    calc
      (phaseOrder - 1) * exponent + exponent =
          (phaseOrder - 1 + 1) * exponent := by ring
      _ = phaseOrder * exponent := by rw [horder]
  have hphaseExponent (i : ι) (hi : i ∈ block) :
      phase i ^ exponent = phase i := by
    change phase i ^ (1 + step * t) = phase i
    rw [pow_add, pow_mul, hphase i hi]
    simp
  have hterm (i : ι) (hi : i ∈ block) :
      first i ^ ((phaseOrder - 1) * exponent) *
          second i ^ exponent =
        (scalar ^ exponent * commonValue ^ exponent) *
          phase i := by
    rw [hsecond i hi]
    have hfactor :
        (scalar * phase i * first i) ^ exponent =
          scalar ^ exponent * phase i ^ exponent *
            first i ^ exponent := by
      simp only [mul_pow]
    rw [hfactor]
    calc
      first i ^ ((phaseOrder - 1) * exponent) *
          (scalar ^ exponent * phase i ^ exponent *
            first i ^ exponent) =
        scalar ^ exponent *
          (first i ^ ((phaseOrder - 1) * exponent) *
            first i ^ exponent) *
          phase i ^ exponent := by ring
      _ = (scalar ^ exponent * commonValue ^ exponent) *
          phase i := by
        rw [← pow_add, hexponent, pow_mul,
          hpower i hi, hphaseExponent i hi]
  calc
    (∑ i ∈ block,
        first i ^ ((phaseOrder - 1) * exponent) *
          second i ^ exponent) =
      ∑ i ∈ block,
        (scalar ^ exponent * commonValue ^ exponent) *
          phase i := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hterm i hi
    _ = (scalar ^ exponent * commonValue ^ exponent) *
          ∑ i ∈ block, phase i := by rw [Finset.mul_sum]
    _ = 0 := by rw [hcancel, mul_zero]

/-- A finite block partition cancels the whole detector sum. On each
class, the powered first row is constant. A class either has zero
phase sum or consists entirely of zero first-row entries. -/
theorem rowDetector_sum_zero_of_block_classes
    {F ι C : Type*} [Field F]
    [Fintype ι] [Fintype C] [DecidableEq C]
    (classOf : ι → C)
    (first second phase : ι → F)
    (scalar : F)
    (phaseOrder step t : ℕ)
    (hphaseOrder : 2 ≤ phaseOrder)
    (hsecond : ∀ i, second i =
      scalar * phase i * first i)
    (hphase : ∀ i, phase i ^ step = 1)
    (hpower : ∀ c : C,
      ∃ commonValue : F,
        ∀ i, classOf i = c →
          first i ^ phaseOrder = commonValue)
    (hcancelOrZero : ∀ c : C,
      (∑ i : ι,
        if classOf i = c then phase i else 0) = 0 ∨
      ∀ i, classOf i = c → first i = 0) :
    (∑ i : ι,
      first i ^
          ((phaseOrder - 1) * (1 + step * t)) *
        second i ^ (1 + step * t)) = 0 := by
  classical
  let term : ι → F := fun i =>
    first i ^ ((phaseOrder - 1) * (1 + step * t)) *
      second i ^ (1 + step * t)
  have hgroup :
      (∑ i : ι, term i) =
        ∑ c : C,
          ∑ i ∈ Finset.univ.filter
            (fun i => classOf i = c), term i := by
    calc
      (∑ i : ι, term i) =
          ∑ i : ι,
            ∑ c : C,
              if classOf i = c then term i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = ∑ c : C,
            ∑ i : ι,
              if classOf i = c then term i else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ c : C,
            ∑ i ∈ Finset.univ.filter
              (fun i => classOf i = c), term i := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_filter]
  rw [hgroup]
  apply Finset.sum_eq_zero
  intro c _
  rcases hcancelOrZero c with hcancel | hzero
  · obtain ⟨commonValue, hcommon⟩ := hpower c
    have hblock := rowDetector_block_sum_zero
      (Finset.univ.filter (fun i => classOf i = c))
      first second phase scalar commonValue
      phaseOrder step t (by omega)
      (by intro i _; exact hsecond i)
      (by intro i _; exact hphase i)
      (by
        intro i hi
        exact hcommon i (Finset.mem_filter.mp hi).2)
      (by simpa only [Finset.sum_filter] using hcancel)
    exact hblock
  · apply Finset.sum_eq_zero
    intro i hi
    have hfirst : first i = 0 :=
      hzero i (Finset.mem_filter.mp hi).2
    have hpositive :
        0 < (phaseOrder - 1) * (1 + step * t) := by
      have hminus : 0 < phaseOrder - 1 := by omega
      exact Nat.mul_pos hminus (by omega)
    simp [term, hfirst, hpositive.ne']

end SymPlGH
