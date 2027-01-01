module

public import SymPlGH.Problem.BooleanCurrentCharacter

/-!
# Signs of the elements of `𝔽₂`

The sign of `z ∈ 𝔽₂` in a commutative ring is `SymPlGH.BooleanCurrent.bitSign z`, `1` at `0` and
`-1` at `1`, that is `(-1)^z`. It turns sums in `𝔽₂` into products. This file adds the sum form, the
image under a ring homomorphism, the power form `(-1)^z.val`, and injectivity in characteristic
zero.
-/

@[expose] public section

namespace SymPlGH.Paper

open SymPlGH.BooleanCurrent Matrix

variable {K : Type*} [CommRing K]

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem bitSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (bitSign (∑ i ∈ s, f i) : K) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact bitSign_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, bitSign_add, ih]

theorem bitSign_mul_self (z : ZMod 2) : (bitSign z : K) * bitSign z = 1 := by
  rw [← bitSign_add, CharTwo.add_self_eq_zero, bitSign_zero]

theorem neg_one_pow_val (z : ZMod 2) : (-1 : K) ^ z.val = bitSign z := by
  rcases zmod2_cases z with rfl | rfl
  · rw [bitSign_zero, ZMod.val_zero, pow_zero]
  · rw [bitSign_one, show (1 : ZMod 2).val = 1 from rfl, pow_one]

theorem bitSign_injective [Nontrivial K] [NeZero (2 : K)] :
    Function.Injective (bitSign : ZMod 2 → K) := by
  have h : (1 : K) ≠ -1 := fun h => NeZero.ne (2 : K) (by
    rw [← one_add_one_eq_two]; nth_rewrite 2 [h]; exact add_neg_cancel 1)
  intro a b hab
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp_all [bitSign_zero, bitSign_one, h.symm]

/-- The character sum over `𝔽₂`. -/
theorem sum_bitSign_mul (u : ZMod 2) :
    ∑ t : ZMod 2, (bitSign (t * u) : ℤ) = if u = 0 then 2 else 0 := by
  revert u; decide

/-- The character sum over `𝔽₂^ι`: `∑_x (-1)^(x·w)` is `2^|ι|` if `w = 0`, else `0`. -/
theorem sum_bitSign_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, (bitSign (x ⬝ᵥ w) : ℤ) = if w = 0 then 2 ^ Fintype.card ι else 0 := by
  simp only [dotProduct, bitSign_sum]
  rw [← Fintype.prod_sum (fun i (t : ZMod 2) => bitSign (t * w i))]
  simp_rw [sum_bitSign_mul]
  split_ifs with h
  · subst h
    simp [Finset.card_univ]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end SymPlGH.Paper
