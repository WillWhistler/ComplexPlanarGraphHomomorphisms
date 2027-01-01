module

public import SymPlGH.Problem.DephasedPrimaryTensor
public import Mathlib.GroupTheory.Exponent
public import Mathlib.Data.Nat.Prime.Basic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Finite power laws for primary projection

A positive Chinese remainder power keeps the two-primary factor and
kills the odd factor. The period of a character of an odd group can
be read from the odd part of a supplied period. Squaring reindexes
such a character table through the square automorphism of the group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

/-- A positive projection power exists even when the two-primary
part has period one. -/
theorem exists_positive_twoPrimaryProjectionExponent (e oddPart : ℕ) (odd : Odd oddPart) :
    ∃ k : ℕ, 0 < k ∧ k ≡ 1 [MOD 2 ^ e] ∧ oddPart ∣ k := by
  have coprime : (2 ^ e).Coprime oddPart := odd.coprime_two_left.pow_left _
  obtain ⟨a,b,aDiv,bDiv,sum_law⟩ := exists_coprime_phase_powers (2 ^ e) oddPart coprime
  have residue := sum_law.of_dvd (dvd_mul_right (2 ^ e) oddPart)
  have vanishes : b % (2 ^ e) = 0 := Nat.mod_eq_zero_of_dvd bDiv
  change (a + b) % (2 ^ e) = 1 % (2 ^ e) at residue
  rw [Nat.add_mod,vanishes,add_zero,Nat.mod_mod] at residue
  let period := 2 ^ e * oddPart
  have positive : 0 < period := Nat.mul_pos (by positivity) odd.pos
  have extra : period ≡ 0 [MOD 2 ^ e] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  exact ⟨a + period,by omega,by simpa only [add_zero] using (show a ≡ 1 [MOD 2 ^ e] from residue).add extra,
    dvd_add aDiv (dvd_mul_left _ _)⟩

/-- Positive projection powers preserve the zero support. -/
theorem twoPrimaryProjection_zero_iff {K : Type} [Field K] {k : ℕ}
    (positive : 0 < k) (x : K) : x ^ k = 0 ↔ x = 0 := by
  constructor
  · contrapose!
    exact pow_ne_zero _
  · intro zero
    rw [zero,zero_pow positive.ne']

end SymPlGH.TwoSorted
