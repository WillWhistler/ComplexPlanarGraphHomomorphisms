module

public import SymPlGH.Core.Boolean.BooleanQuadraticRefinement
public import Mathlib.Tactic

/-!
# Boolean sign orthogonality over a commutative ring

The sign character has an exact finite product formula. Summing all
binary coordinates annihilates every nonzero linear character.
-/

@[expose] public section

namespace SymPlGH.Core
open scoped Classical BigOperators

variable {K I : Type} [CommRing K]

/-- The sign of a sum is the product of the signs. -/
theorem booleanSign_finset_sum
    (s : Finset I) (f : I → ZMod 2) :
    booleanSign (K := K) (∑ i ∈ s, f i) =
      ∏ i ∈ s, booleanSign (K := K) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [booleanSign]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha,
        booleanSign_add, ih]

/-- The sign of a full sum is the product of the signs. -/
theorem booleanSign_sum_univ
    [Fintype I] (f : I → ZMod 2) :
    booleanSign (K := K) (∑ i, f i) =
      ∏ i, booleanSign (K := K) (f i) := by
  classical
  exact booleanSign_finset_sum Finset.univ f

/-- The sum of the signs of `x * a` over `ZMod 2` is `2` if `a = 0` and `0` otherwise. -/
theorem sum_booleanSign_mul (a : ZMod 2) :
    (∑ x : ZMod 2, booleanSign (K := K) (x * a)) =
      if a = 0 then (2 : K) else 0 := by
  have h : (∑ x : ZMod 2, booleanSign (K := K) (x * a)) =
      ∑ x : Fin 2, booleanSign (K := K) ((ZMod.finEquiv 2 x) * a) := by
    apply Fintype.sum_equiv (ZMod.finEquiv 2).toEquiv
    intro x
    rfl
  rw [h, Fin.sum_univ_two]
  rw [show (ZMod.finEquiv 2 0 : ZMod 2) = 0 by rfl,
    show (ZMod.finEquiv 2 1 : ZMod 2) = 1 by rfl]
  have ha : a = 0 ∨ a = 1 := by
    have h : a.val = 0 ∨ a.val = 1 := by
      have hlt := a.val_lt
      omega
    rcases h with h | h
    · left
      rw [← ZMod.natCast_zmod_val a, h]
      rfl
    · right
      rw [← ZMod.natCast_zmod_val a, h]
      rfl
  rcases ha with rfl | rfl <;> norm_num [booleanSign]

/-- Orthogonality of an arbitrary finite Boolean linear character. -/
theorem sum_booleanSign_linear
    [Fintype I] (coeff : I → ZMod 2) :
    (∑ bits : I → ZMod 2,
      booleanSign (K := K)
        (∑ i, bits i * coeff i)) =
      if ∀ i, coeff i = 0 then
        (2 : K) ^ Fintype.card I else 0 := by
  classical
  calc
    (∑ bits : I → ZMod 2,
      booleanSign (K := K)
        (∑ i, bits i * coeff i)) =
      ∑ bits : I → ZMod 2,
        ∏ i, booleanSign (K := K) (bits i * coeff i) := by
          apply Finset.sum_congr rfl
          intro bits _
          exact booleanSign_sum_univ _
    _ = ∏ i, ∑ bit : ZMod 2,
          booleanSign (K := K) (bit * coeff i) := by
            rw [← Fintype.prod_sum
              (f := fun i (bit : ZMod 2) =>
                booleanSign (K := K) (bit * coeff i))]
    _ = if ∀ i, coeff i = 0 then
          (2 : K) ^ Fintype.card I else 0 := by
            simp only [sum_booleanSign_mul]
            by_cases hzero : ∀ i, coeff i = 0
            · simp [hzero]
            · obtain ⟨i, hi⟩ := not_forall.mp hzero
              rw [ite_eq_right hzero]
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (by simp [hi])

end SymPlGH.Core
