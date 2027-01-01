module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithPivotColumn
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

/-!
# Common-factor algebra for prime-power Smith pivots

A zero canonical entry receives the full modulus exponent as its
truncated valuation. The minimum truncated valuation among active
entries supplies a common power of the prime. A pivot with a unit
factor can clear any entry carrying that power, and elementary
subtraction preserves the common-factor ideal.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Truncate the natural `p`-valuation at the fixed modulus exponent,
assigning the full exponent to zero. -/
def truncatedPVal (p exponent entry : ℕ) : ℕ :=
  if entry = 0 then exponent else min exponent (padicValNat p entry)

/-- The truncated `p`-adic valuation is at most the exponent. -/
theorem truncatedPVal_le_exponent
    (p exponent entry : ℕ) :
    truncatedPVal p exponent entry ≤ exponent := by
  by_cases hzero : entry = 0 <;>
    simp [truncatedPVal, hzero]

/-- The truncated valuation always names a power dividing the
numeric entry, including zero. Only `p ≠ 1` is needed here. -/
theorem pow_truncatedPVal_dvd
    (p exponent entry : ℕ) (hp : p ≠ 1) :
    p ^ truncatedPVal p exponent entry ∣ entry := by
  by_cases hzero : entry = 0
  · simp [truncatedPVal, hzero]
  · rw [truncatedPVal, ite_eq_right hzero]
    exact (Nat.pow_dvd_iff_le_multiplicity hp hzero).2
      (by rw [← Nat.padicValNat_def]; exact Nat.min_le_right _ _)

private theorem foldl_min_le_start
    (start : ℕ) (values : List ℕ) :
    values.foldl min start ≤ start := by
  induction values generalizing start with
  | nil => exact le_refl _
  | cons value tail ih =>
      exact (ih (min start value)).trans (min_le_left _ _)

private theorem foldl_min_le_mem
    (start value : ℕ) (values : List ℕ)
    (hmem : value ∈ values) :
    values.foldl min start ≤ value := by
  induction values generalizing start with
  | nil => simp at hmem
  | cons head tail ih =>
      rcases List.mem_cons.mp hmem with h | h
      · subst value
        exact (foldl_min_le_start (min start head) tail).trans
          (min_le_right _ _)
      · exact ih (min start head) h

/-- A nonzero canonical residue below a positive prime-power modulus
has valuation below the exponent and a unit factor. -/
theorem canonicalPrimePowerEntry_unitFactor
    (p exponent entry : ℕ)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hentry : entry ≠ 0) (hcanonical : entry < p ^ exponent) :
    truncatedPVal p exponent entry < exponent ∧
      entry = p ^ truncatedPVal p exponent entry *
        Nat.divMaxPow entry p ∧
      IsUnit ((Nat.divMaxPow entry p : ℕ) :
        ZMod (p ^ exponent)) := by
  have hvaluation : padicValNat p entry < exponent := by
    by_contra hnot
    have hpower : p ^ exponent ∣ entry :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hentry).2
        (by rw [← Nat.padicValNat_def]; exact Nat.le_of_not_gt hnot)
    have hle : p ^ exponent ≤ entry :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hentry) hpower
    exact (Nat.not_le_of_gt hcanonical) hle
  have htruncated :
      truncatedPVal p exponent entry = padicValNat p entry := by
    simp [truncatedPVal, hentry, Nat.min_eq_right
      (Nat.le_of_lt hvaluation)]
  refine ⟨htruncated ▸ hvaluation, ?_, ?_⟩
  · rw [htruncated]
    rw [Nat.padicValNat_def]
    exact (Nat.pow_multiplicity_mul_divMaxPow p entry).symm
  · exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp
      hexponent).2 (Nat.not_dvd_divMaxPow hp.one_lt hentry)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
