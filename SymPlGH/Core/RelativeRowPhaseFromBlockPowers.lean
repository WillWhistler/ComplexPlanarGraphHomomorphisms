module

public import SymPlGH.Core.BoundedPowerSumNonvanishing

/-!
# Relative row phases from powered block alternatives

Liu–Meng, arXiv:2608.14845, Lemma 8.2 applies Block
Orthogonality to entrywise powers. On one nonempty magnitude block,
each positive power either makes the entire two rows proportional or
has zero power sum on that block. Bounded nonvanishing forces the
first case for some power at most the domain size. This module
isolates that implication and the resulting common torsion bound.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators

/-- A single nonzero block detects one power at which the full rows
are proportional. The bound on the block size pays for the permitted
power range. -/
theorem exists_power_proportional_of_block_alternative
    {F ι : Type*} [Field F] [CharZero F]
    (block support : Finset ι)
    (first second product : ι → F)
    (bound : ℕ)
    (hblock : block.Nonempty)
    (hblockNonzero : ∀ i ∈ block, product i ≠ 0)
    (hsize : block.card ≤ bound)
    (halternative : ∀ m : ℕ, 0 < m → m ≤ bound →
      (∃ scalar : F,
        ∀ i ∈ support,
          second i ^ m = scalar * first i ^ m) ∨
      (∑ i ∈ block, product i ^ m) = 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ bound ∧
      ∃ scalar : F,
        ∀ i ∈ support,
          second i ^ m = scalar * first i ^ m := by
  obtain ⟨m, hm, hblockBound, hsum⟩ :=
    exists_nonzero_finset_powerSum_le_card
      block product hblock hblockNonzero
  have hbound : m ≤ bound := hblockBound.trans hsize
  rcases halternative m hm hbound with hproportional | hzero
  · exact ⟨m, hm, hbound, hproportional⟩
  · exact False.elim (hsum hzero)

/-- If every positive power up to the size bound has the stated
alternative, the relative ratios of all entries in the common
support are killed by any common multiple of those powers. -/
theorem relative_row_phase_pow_of_block_alternative
    {F ι : Type*} [Field F] [CharZero F]
    (block support : Finset ι)
    (first second product : ι → F)
    (anchor : ι) (hanchor : anchor ∈ support)
    (hfirst : ∀ i ∈ support, first i ≠ 0)
    (hsecond : ∀ i ∈ support, second i ≠ 0)
    (bound common : ℕ)
    (hblock : block.Nonempty)
    (hblockNonzero : ∀ i ∈ block, product i ≠ 0)
    (hsize : block.card ≤ bound)
    (halternative : ∀ m : ℕ, 0 < m → m ≤ bound →
      (∃ scalar : F,
        ∀ i ∈ support,
          second i ^ m = scalar * first i ^ m) ∨
      (∑ i ∈ block, product i ^ m) = 0)
    (hcommon : ∀ m : ℕ, 0 < m → m ≤ bound → m ∣ common) :
    ∀ i ∈ support,
      ((second i / first i) /
        (second anchor / first anchor)) ^ common = 1 := by
  obtain ⟨m, hm, hbound, scalar, hproportional⟩ :=
    exists_power_proportional_of_block_alternative
      block support first second product bound
      hblock hblockNonzero hsize halternative
  have hphase :=
    relative_row_ratio_pow_eq_one_of_power_proportional
      support first second anchor hanchor hfirst hsecond
      m scalar hproportional
  intro i hi
  obtain ⟨multiple, hmultiple⟩ := hcommon m hm hbound
  rw [hmultiple, pow_mul, hphase i hi, one_pow]

/-- Normalize relative phases at an anchor and put phase one on zero
coordinates. Equal row supports make the resulting scalar identity
valid on the entire finite column domain. -/
theorem exists_global_relative_row_phase
    {F ι : Type*} [Field F]
    (first second : ι → F)
    (anchor : ι)
    (hfirstAnchor : first anchor ≠ 0)
    (hsecondAnchor : second anchor ≠ 0)
    (hsameZero : ∀ i, first i = 0 ↔ second i = 0)
    (common : ℕ)
    (hphase : ∀ i, first i ≠ 0 →
      ((second i / first i) /
        (second anchor / first anchor)) ^ common = 1) :
    ∃ scalar : F, ∃ phase : ι → F,
      scalar ≠ 0 ∧
      (∀ i, second i = scalar * phase i * first i) ∧
      (∀ i, phase i ^ common = 1) ∧
      phase anchor = 1 := by
  classical
  let scalar := second anchor / first anchor
  have hscalar : scalar ≠ 0 :=
    div_ne_zero hsecondAnchor hfirstAnchor
  let phase : ι → F := fun i =>
    if first i = 0 then 1 else
      (second i / first i) / scalar
  refine ⟨scalar, phase, hscalar, ?_, ?_, ?_⟩
  · intro i
    by_cases hzero : first i = 0
    · have hsecondZero := (hsameZero i).mp hzero
      simp [phase, hzero, hsecondZero]
    · simp only [phase, ite_eq_right hzero]
      dsimp [scalar]
      field_simp [hzero, hfirstAnchor, hsecondAnchor]
  · intro i
    by_cases hzero : first i = 0
    · simp [phase, hzero]
    · simpa only [phase, ite_eq_right hzero, scalar]
        using hphase i hzero
  · simp [phase, hfirstAnchor, hsecondAnchor, scalar]

end SymPlGH
