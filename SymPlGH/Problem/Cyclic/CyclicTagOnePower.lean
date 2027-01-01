module

public import SymPlGH.Problem.Cyclic.CyclicMarkTags
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductWordWitness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Products and odd tags in a cyclic refinement

The grade of an actual product label is the sum of the local grades,
so it admits the sum of the refined tags. At a nontrivial two-power
period an odd tag has a positive inverse representative. Repeating
that label preserves its zero support and gives a label at tag one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

private theorem two_dvd_two_pow {exponent : ℕ} (nontrivial : 0 < exponent) : 2 ∣ 2 ^ exponent := by
  cases exponent with
  | zero => omega
  | succ k => rw [pow_succ]; exact dvd_mul_left _ _

/-- The positive least inverse of an odd tag lies below the
nontrivial two-power period. -/
theorem exists_positive_inverse_of_oddTag {exponent tag : ℕ}
    (nontrivial : 0 < exponent) (odd : Odd tag) :
    ∃ power : ℕ, 0 < power ∧ power < 2 ^ exponent ∧ power * tag ≡ 1 [MOD 2 ^ exponent] := by
  let period := 2 ^ exponent
  have positive : 0 < period := by dsimp only [period]; positivity
  have wide : 1 < period := lt_of_lt_of_le (by decide : 1 < 2)
    (Nat.le_of_dvd positive (two_dvd_two_pow nontrivial))
  let _ : NeZero period := ⟨positive.ne'⟩
  let inv := (tag : ZMod period)⁻¹
  have coprime : tag.Coprime period := odd.coprime_two_right.pow_right _
  have equation : inv.val * tag ≡ 1 [MOD period] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact ZMod.val_inv_mul coprime
  have live : 0 < inv.val := by
    by_contra! no
    have read := Nat.mod_eq_of_modEq equation wide
    simp [Nat.eq_zero_of_le_zero no] at read
  exact ⟨inv.val,live,ZMod.val_lt inv,equation⟩

/-- Repeat the original marks of an odd-degree word to read its
tag-one power in the same palette. -/
theorem exists_tagOnePowerWord_of_oddDegree {A K : Type} [Field K]
    (fields : List (A → K)) (grade : Fin fields.length → ℕ) (word : List (Fin fields.length))
    {order exponent degree : ℕ} (positive : 0 < exponent) (divides : order ∣ 2 ^ exponent)
    (odd : Odd degree) (legal : (word.map grade).sum ≡ degree [MOD order]) :
    ∃ power : ℕ, 0 < power ∧ power < 2 ^ exponent ∧ power * degree ≡ 1 [MOD 2 ^ exponent] ∧
      let tags := (List.replicate power word).flatten
      (tags.map grade).sum ≡ 1 [MOD order] ∧
      gradedProductTable fields tags = gradedProductTable fields word ^ power := by
  obtain ⟨power,live,within,inverse⟩ := exists_positive_inverse_of_oddTag positive odd
  have gradeRead (k : ℕ) : (((List.replicate k word).flatten).map grade).sum = k*(word.map grade).sum := by
    induction k with
    | zero => simp
    | succ k read => simp only [List.replicate_succ,List.flatten_cons,List.map_append,List.sum_append,read,Nat.succ_mul,add_comm]
  have powerRead (k : ℕ) : gradedProductTable fields (List.replicate k word).flatten = gradedProductTable fields word ^ k := by
    induction k with
    | zero => simp [gradedProductTable]
    | succ k read => simp only [List.replicate_succ,List.flatten_cons,gradedProductTable_append,read,pow_succ']
  refine ⟨power,live,within,inverse,?_,powerRead power⟩
  rw [gradeRead]
  exact (legal.mul_left power).trans (inverse.of_dvd divides)

end SymPlGH.TwoSorted
