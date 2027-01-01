module

public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Fixed-dimensional grids from an input-paid unary bound

For a fixed palette size `t`, the number of bounded occurrence-count
vectors is `(m+1)^t`. This program prints their positional rows of
binary naturals from a unary input `m`. The arity `t` is fixed when the
machine is built; the variable bound `m` is paid for by its input word.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The inclusive range `0, ..., m` from a unary `m`. -/
noncomputable def unaryRangeInclusive :
    Program ℕ (List ℕ)
      unaryNatBitEncoding (listBitEncoding natBitEncoding) :=
  unaryRange.comp
    (addUnary.comp
      ((Program.identity unaryNatBitEncoding).fanout
        (constant unaryNatBitEncoding unaryNatBitEncoding 1)))

/-- The program returns `0, …, m` for a unary input `m`. -/
@[simp] theorem unaryRangeInclusive_run (m : ℕ) :
    unaryRangeInclusive.run m = List.range (m + 1) := by
  simp [unaryRangeInclusive]

/-- Enumerate the full fixed-dimensional grid of positional count rows.
The output list is allowed to contain repeated rows only if the
underlying range did, which it does not. -/
noncomputable def fixedCountVectorGrid (dimension : ℕ) :
    Program ℕ (List (List ℕ))
      unaryNatBitEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  (fixedCartesianPowerFramedList natBitEncoding dimension).comp
    unaryRangeInclusive

/-- The grid program lists the `dimension`-fold cartesian power of `0, …, m`. -/
@[simp] theorem fixedCountVectorGrid_run
    (dimension m : ℕ) :
    (fixedCountVectorGrid dimension).run m =
      (fixedCartesianPowerFramedList natBitEncoding dimension).run
        (List.range (m + 1)) := by
  simp [fixedCountVectorGrid]

/-- Exact output count; for fixed `dimension` this is polynomial in
the input-paid bound. -/
theorem fixedCountVectorGrid_length
    (dimension m : ℕ) :
    ((fixedCountVectorGrid dimension).run m).length =
      (m + 1) ^ dimension := by
  rw [fixedCountVectorGrid_run,
    fixedCartesianPowerFramedList_length]
  simp

/-- Every positional row printed by the grid has the fixed palette
dimension. -/
theorem fixedCountVectorGrid_tuple_length
    (dimension m : ℕ) (row : List ℕ)
    (hmem : row ∈ (fixedCountVectorGrid dimension).run m) :
    row.length = dimension := by
  rw [fixedCountVectorGrid_run] at hmem
  exact fixedCartesianPowerFramedList_tuple_length
    natBitEncoding dimension (List.range (m + 1)) row hmem

/-- Every printed count is at most the input-paid unary bound. -/
theorem fixedCountVectorGrid_tuple_bounded
    (dimension m : ℕ) (row : List ℕ)
    (hmem : row ∈ (fixedCountVectorGrid dimension).run m) :
    ∀ value ∈ row, value ≤ m := by
  rw [fixedCountVectorGrid_run] at hmem
  intro value hvalue
  exact Nat.le_of_lt_succ (List.mem_range.mp
    (fixedCartesianPowerFramedList_tuple_mem
      natBitEncoding dimension (List.range (m + 1)) row
      hmem value hvalue))

/-- The grid contains every positional row of bounded counts. -/
theorem fixedCountVectorGrid_mem_of_bounded
    (dimension m : ℕ) (row : List ℕ)
    (hlength : row.length = dimension)
    (hbound : ∀ value ∈ row, value ≤ m) :
    row ∈ (fixedCountVectorGrid dimension).run m := by
  rw [fixedCountVectorGrid_run]
  apply fixedCartesianPowerFramedList_mem_of_forall_mem
    natBitEncoding dimension (List.range (m + 1)) row hlength
  intro value hmem
  exact List.mem_range.mpr (Nat.lt_succ_of_le (hbound value hmem))

end SymPlGH.Complexity.Structured
