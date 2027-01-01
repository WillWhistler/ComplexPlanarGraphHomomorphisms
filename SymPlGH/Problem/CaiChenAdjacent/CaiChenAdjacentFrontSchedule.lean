module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSequenceClassRepresentative
public import SymPlGH.Core.AdjacentTranspositionComputableWord

/-!
# A short adjacent schedule bringing one coordinate to the front

The executable transposition word supplies at most `2n+1` adjacent
swaps on a carrier of size `n+1`. Reversing the physical coordinate
transport sends the selected original coordinate to position zero.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core

/-- A typed coordinate sequence acts by the reverse product of its
individual transpositions on the queried new-order row. -/
theorem inverseTypedSwapSequence_eq_reverseProduct
    {d n : ℕ}
    (positions : List (Fin n × Fin n))
    (tuple : Fin n → Fin d) :
    inverseTypedSwapSequence positions tuple =
      tuple ∘
        ((positions.reverse.map fun pair =>
          Equiv.swap pair.1 pair.2).prod) := by
  induction positions with
  | nil => rfl
  | cons pair rest ih =>
      funext index
      simp only [inverseTypedSwapSequence, swapTuple,
        Function.comp_apply, List.reverse_cons,
        List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton]
      rw [congrFun ih (Equiv.swap pair.1 pair.2 index)]
      rw [Equiv.Perm.mul_apply]
      rfl

/-- Reversing a list of transpositions inverts its permutation
product. -/
theorem typedSwapProduct_reverse
    {n : ℕ} (positions : List (Fin n × Fin n)) :
    (positions.reverse.map fun pair =>
      Equiv.swap pair.1 pair.2).prod =
    ((positions.map fun pair =>
      Equiv.swap pair.1 pair.2).prod)⁻¹ := by
  induction positions with
  | nil => simp
  | cons pair rest ih =>
      simp only [List.reverse_cons, List.map_append,
        List.prod_append, List.map_cons,
        List.prod_cons]
      rw [ih]
      simp

end SymPlGH.Problem.CaiChen
