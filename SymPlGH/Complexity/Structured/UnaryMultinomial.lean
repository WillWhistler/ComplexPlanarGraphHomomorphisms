module

public import SymPlGH.Complexity.Structured.UnaryFactorial
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.ProductRouting
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Fintype.Order

/-!
# Source-paid multinomial coefficients

A framed list of unary marker lists represents a finite exponent
allocation. Each marker pays for its factorial work and output bits.
The numerator is the factorial of all markers flattened together;
the denominator is the product of the factorials of each block.
Binary natural division computes their exact quotient. This gives
a standard-TM2 multinomial primitive for the changing degree used
by bounded-monomial action tables.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- The multinomial coefficient of a physical list of unary exponent
blocks, indexed by its actual finite positions. -/
def markerMultinomial (blocks : List (List Unit)) : ℕ :=
  Nat.multinomial Finset.univ
    (fun i : Fin blocks.length => (blocks.get i).length)

/-- The finite-index sum of block lengths equals the length of the
flattened physical marker list. -/
theorem markerBlocks_length_sum
    (blocks : List (List Unit)) :
    blocks.flatten.length =
      ∑ i : Fin blocks.length, (blocks.get i).length := by
  rw [List.length_flatten, ← List.sum_ofFn]
  conv_lhs => rw [← List.ofFn_get blocks]
  simp only [List.map_ofFn, Function.comp_def]

/-- The finite-index factorial denominator is the product of the
physically mapped factorial list. -/
theorem markerBlocks_factorial_prod
    (blocks : List (List Unit)) :
    (blocks.map fun block => block.length.factorial).prod =
      ∏ i : Fin blocks.length,
        (blocks.get i).length.factorial := by
  rw [← List.prod_ofFn]
  conv_lhs => rw [← List.ofFn_get blocks]
  simp only [List.map_ofFn, Function.comp_def]

/-- Direct quotient formula used by the machine. -/
theorem markerMultinomial_eq_factorial_quotient
    (blocks : List (List Unit)) :
    markerMultinomial blocks =
      blocks.flatten.length.factorial /
        (blocks.map fun block =>
          block.length.factorial).prod := by
  simp only [markerMultinomial, Nat.multinomial]
  rw [markerBlocks_length_sum,
    markerBlocks_factorial_prod]

/-- Standard-TM2 multinomial compiler on physically unary exponent
blocks. The number of blocks may vary, but all exponent work is paid
for by the marker frames in the input. -/
noncomputable def multinomialFromMarkerBlocks :
    Program (List (List Unit)) ℕ
      (listBitEncoding (listBitEncoding unitBitEncoding))
      natBitEncoding := by
  let numerator :=
    factorialFromMarkers.comp
      (flattenFramedList unitBitEncoding)
  let denominator :=
    naturalListProduct.comp
      (mapFramedList factorialFromMarkers)
  let quotient :=
    (projectFirst natBitEncoding natBitEncoding).comp
      naturalDivMod
  exact (quotient.comp
    (numerator.fanout denominator)).transport
      markerMultinomial
      (by
        intro blocks
        simp only [quotient, numerator, denominator,
          Program.comp_run, Program.fanout_run,
          projectFirst_run, naturalDivMod_run,
          factorialFromMarkers_run,
          flattenFramedList_run,
          naturalListProduct_run, mapFramedList_run]
        exact (markerMultinomial_eq_factorial_quotient blocks).symm)

/-- The program returns the multinomial coefficient of the block sizes. -/
@[simp] theorem multinomialFromMarkerBlocks_run
    (blocks : List (List Unit)) :
    multinomialFromMarkerBlocks.run blocks =
      markerMultinomial blocks := rfl

end SymPlGH.Complexity.Structured
