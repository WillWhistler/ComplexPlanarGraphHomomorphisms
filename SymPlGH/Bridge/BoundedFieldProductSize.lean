module

public import SymPlGH.Statement.CoordinateVariableProductSize

/-!
# Uniform size of a bounded list of variable field factors

The exact coordinate theorem bounds the encoded product by the
entire framed factor-list word. This elementary form replaces that word
by a factor-count bound and one uniform per-factor bound. It bounds
the Pfaffian accumulator through its recorded signed pivot factors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- If every entry of a list has encoded size at most `bound`, the encoded list has at most `1 +
    length * (bound + 1)` tokens. -/
theorem listEncodingTokenCount_le_of_each_size
    {α : Type*} (E : BitEncoding α)
    (xs : List α) (bound : ℕ)
    (hsize : ∀ x ∈ xs, E.size x ≤ bound) :
    listEncodingTokenCount E xs ≤
      1 + xs.length * (bound + 1) := by
  induction xs with
  | nil => simp [listEncodingTokenCount]
  | cons x xs ih =>
      have hx : E.size x ≤ bound :=
        hsize x (by simp)
      have hxs : ∀ y ∈ xs, E.size y ≤ bound := by
        intro y hy
        exact hsize y (by simp [hy])
      have htail := ih hxs
      simp only [listEncodingTokenCount,
        List.length_cons]
      calc
        E.size x + 1 + listEncodingTokenCount E xs ≤
            bound + 1 +
              (1 + xs.length * (bound + 1)) := by omega
        _ = 1 + (xs.length + 1) *
            (bound + 1) := by ring

/-- If a list has at most `countBound` factors, each of encoded size at most `factorSizeBound`, its
    product has encoded size at most `P.variableProductCost * (1 + countBound * (factorSizeBound +
    1))`. -/
theorem boundedVariableFieldProduct_size_le
    {d : ℕ} (P : Presentation d)
    (xs : List P.K)
    (countBound factorSizeBound : ℕ)
    (hcount : xs.length ≤ countBound)
    (hsize : ∀ x ∈ xs,
      P.bitEncoding.size x ≤ factorSizeBound) :
    P.bitEncoding.size xs.prod ≤
      P.variableProductCost *
        (1 + countBound *
          (factorSizeBound + 1)) := by
  have htokens :=
    listEncodingTokenCount_le_of_each_size
      P.bitEncoding xs factorSizeBound hsize
  have hproduct :=
    P.variableListProduct_size_le xs
  calc
    P.bitEncoding.size xs.prod ≤
        P.variableProductCost *
          listEncodingTokenCount P.bitEncoding xs :=
      hproduct
    _ ≤ P.variableProductCost *
          (1 + xs.length *
            (factorSizeBound + 1)) :=
      Nat.mul_le_mul_left _ htokens
    _ ≤ P.variableProductCost *
          (1 + countBound *
            (factorSizeBound + 1)) := by
      gcongr

end SymPlGH.Bridge
