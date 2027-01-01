module

public import SymPlGH.Complexity.Structured.GaussianPairBlockProduct

/-!
# Exact value when a pivot block is appended

The costed block accumulator appends one unary or one pair tag per
successful step. These identities relate that physical append to the
phase-sensitive factor used in the source-sum recurrence.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- Appending a unary tag to the block product multiplies its value by `1 + ι ^ tag`, where `ι ^ 2
    = -1`. -/
theorem gaussianBlockProduct_value_append_unary
    {K : Type*} [CommRing K]
    (ι : K) (hι : ι ^ 2 = -1)
    (unary : List (Fin 4))
    (pairs : List (Fin 4 × Fin 4))
    (tag : Fin 4) :
    gaussianPairValue ι
        (gaussianBlockProduct (unary ++ [tag]) pairs) =
      gaussianPairValue ι
          (gaussianBlockProduct unary pairs) *
        (1 + fourthPhase ι (tag.val : ZMod 4)) := by
  rw [gaussianBlockProduct_value ι hι,
    gaussianBlockProduct_value ι hι]
  simp only [List.map_append, List.map_cons,
    List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]
  ring

/-- Appending a pair tag to the block product multiplies its value by the corresponding hyperbolic
    block factor, where `ι ^ 2 = -1`. -/
theorem gaussianBlockProduct_value_append_pair
    {K : Type*} [CommRing K]
    (ι : K) (hι : ι ^ 2 = -1)
    (unary : List (Fin 4))
    (pairs : List (Fin 4 × Fin 4))
    (first second : Fin 4) :
    gaussianPairValue ι
        (gaussianBlockProduct unary
          (pairs ++ [(first, second)])) =
      gaussianPairValue ι
          (gaussianBlockProduct unary pairs) *
        booleanHyperbolicBlock ι
          (first.val : ZMod 4)
          (second.val : ZMod 4) := by
  rw [gaussianBlockProduct_value ι hι,
    gaussianBlockProduct_value ι hι]
  simp only [List.map_append, List.map_cons,
    List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]
  ring

end SymPlGH.Complexity.Structured
