module

public import SymPlGH.Core.Finite.FiniteGroupNeutralCable
/-!
# Scalar step for an inverse cap between two copy blocks

A nonempty tuple equal to one constant tuple has a unique constant.
Attaching an inverse cap to the two outer copy labels therefore adds
one inverse-pair condition with coefficient one. The cap reads the
right label before the left label, matching the physical outer-cap
attachment order.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {G K : Type} [Fintype G] [DecidableEq G] [CommSemiring K]

/-- Summation over a candidate constant label of a nonempty tuple
selects the tuple's first coordinate when the tuple is constant. -/
theorem constantTuple_sum
    (m : ℕ) (hm : 0 < m) (tuple : Fin m → G) (f : G → K) :
    (∑ x : G, (if tuple = (fun _ => x) then (1 : K) else 0) * f x) =
      if tuple = (fun _ => tuple ⟨0, hm⟩)
      then f (tuple ⟨0, hm⟩) else 0 := by
  classical
  let zero : Fin m := ⟨0, hm⟩
  have heq (x : G) :
      (tuple = fun _ => x) ↔
        (tuple = fun _ => tuple zero) ∧ x = tuple zero := by
    constructor
    · intro h
      have hx := congrFun h zero
      constructor
      · simpa [hx] using h
      · simpa using hx.symm
    · rintro ⟨h, hx⟩
      simpa [hx] using h
  by_cases h : tuple = fun _ => tuple zero
  · have heq' (x : G) : (tuple = fun _ => x) ↔ x = tuple zero := by
      constructor
      · intro hx
        have hv := congrFun hx zero
        simpa using hv.symm
      · intro hx
        subst x
        exact h
    calc
      (∑ x : G, (if tuple = (fun _ => x) then (1 : K) else 0) * f x) =
          f (tuple zero) := by simp [heq']
      _ = (if tuple = (fun _ => tuple zero) then f (tuple zero) else 0) :=
          (ite_eq_left h).symm
  · have hne (x : G) : tuple ≠ fun _ => x := by
      intro hx
      exact h ((heq x).mp hx).1
    simp only [hne, ite_false, zero_mul, Finset.sum_const_zero]

end SymPlGH.Core
