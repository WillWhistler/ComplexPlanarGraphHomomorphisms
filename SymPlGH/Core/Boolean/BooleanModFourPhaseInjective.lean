module

public import SymPlGH.Core.Boolean.BooleanModFourPhaseCharacter
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Faithfulness of a fourth-root phase

Over a characteristic-zero field, an element whose square is `-1` has
order four. Thus its four powers distinguish the mod-four exponents.
-/

@[expose] public section

namespace SymPlGH.Core

/-- A primitive fourth root gives an injective mod-four phase map in
characteristic zero. -/
theorem fourthPhase_injective
    {K : Type} [Field K] [CharZero K]
    (ι : K) (hι : ι ^ 2 = -1) :
    Function.Injective (fourthPhase ι) := by
  have hneone : ι ≠ 1 := by
    intro h
    rw [h] at hι
    norm_num at hι
  have hnenegone : ι ≠ -1 := by
    intro h
    rw [h] at hι
    norm_num at hι
  have horder : orderOf ι = 4 := by
    apply (orderOf_eq_iff (x := ι) (by omega)).mpr
    constructor
    · calc
        ι ^ 4 = (ι ^ 2) ^ 2 := by ring
        _ = (-1 : K) ^ 2 := by rw [hι]
        _ = 1 := by ring
    · intro m hm hp
      interval_cases m
      case «1» => simpa using hneone
      case «2» =>
        simpa [hι] using (show (-1 : K) ≠ 1 by norm_num)
      case «3» =>
        have hnegone : -ι ≠ (1 : K) := by
          intro h
          apply hnenegone
          calc
            ι = -(-ι) := by simp
            _ = -1 := congrArg Neg.neg h
        simpa [pow_succ, hι] using hnegone
  intro a b hab
  apply ZMod.val_injective
  apply (pow_injOn_Iio_orderOf (x := ι))
  · simpa [horder] using a.val_lt
  · simpa [horder] using b.val_lt
  exact hab

/-- Every fourth root is one of the four literal powers of a
supplied square root of minus one. -/
theorem exists_fourthPhase_of_pow_four_eq_one
    {K : Type} [Field K] (ι : K) (hι : ι ^ 2 = -1) (z : K) (hz : z ^ 4 = 1) :
    ∃ phase : ZMod 4, z = fourthPhase ι phase := by
  have first : (z - 1) * (z + 1) = z ^ 2 - 1 := by ring
  have second : (z - ι) * (z + ι) = z ^ 2 + 1 := by
    calc
      _ = z ^ 2 - ι ^ 2 := by ring
      _ = _ := by rw [hι, sub_neg_eq_add]
  have factors : ((z - 1) * (z + 1)) * ((z - ι) * (z + ι)) = 0 := by
    rw [first, second, show (z ^ 2 - 1) * (z ^ 2 + 1) = z ^ 4 - 1 by ring, hz, sub_self]
  rcases mul_eq_zero.mp factors with real | imaginary
  · rcases mul_eq_zero.mp real with plus | minus
    · exact ⟨0, (sub_eq_zero.mp plus).trans (fourthPhase_zero ι).symm⟩
    · exact ⟨2, (eq_neg_of_add_eq_zero_left minus).trans (fourthPhase_two ι hι).symm⟩
  · rcases mul_eq_zero.mp imaginary with plus | minus
    · exact ⟨1, (sub_eq_zero.mp plus).trans (fourthPhase_one ι).symm⟩
    · exact ⟨3, (eq_neg_of_add_eq_zero_left minus).trans (fourthPhase_three ι hι).symm⟩

end SymPlGH.Core
