module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedOneVariableRows
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnRowProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Source-paid pivot search in one fixed-cyclic column

Repeated sparse terms are summed before testing a matrix entry.
The fixed-modulus program reads a binary column index, scans every
framed equation, and returns the first row with a nonzero aggregated
coefficient. The all-zero sentinel is the physical row count.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithPivotColumn.N := natBitEncoding
open FiniteNetworkCyclicSmithPivotColumn
abbrev FiniteNetworkCyclicSmithPivotColumn.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithPivotColumn.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithPivotColumn.Row := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSmithPivotColumn.Rows := listBitEncoding Row
abbrev ColumnTerms := prodBitEncoding N Terms
abbrev ColumnRow := prodBitEncoding N Row
noncomputable abbrev FiniteNetworkCyclicSmithPivotColumn.Input :=
  prodBitEncoding N sizedSystemEncoding

/-- Aggregated coefficient at one column of a sparse row. Repeated
entries contribute with their original multiplicity. -/
def rowCoefficientAt
    (modulus column : ℕ) (terms : List (ℕ × ℕ)) : ℕ :=
  ((terms.map fun term => if term.1 = column then term.2 else 0).sum) %
    modulus

/-- One framed term contributes its coefficient exactly when it has
the supplied source-encoded column index. -/
noncomputable def cyclicCoefficientTermProgram :
    Program (ℕ × (ℕ × ℕ)) ℕ
      (prodBitEncoding N Term) N := by
  let In := prodBitEncoding N Term
  let column : Program _ ℕ In N := projectFirst N Term
  let term : Program _ (ℕ × ℕ) In Term := projectSecond N Term
  let index : Program _ ℕ In N :=
    (projectFirst N N).comp term
  let coefficient : Program _ ℕ In N :=
    (projectSecond N N).comp term
  let chosen : Program _ Bool In boolBitEncoding :=
    equal.comp (index.fanout column)
  exact (selectByBool N).comp
    (chosen.fanout
      (coefficient.fanout (constant In N 0)))

/-- The coefficient term program returns the coefficient of a term at the column. -/
@[simp] theorem cyclicCoefficientTermProgram_run
    (column : ℕ) (term : ℕ × ℕ) :
    cyclicCoefficientTermProgram.run (column, term) =
      if term.1 = column then term.2 else 0 := by
  simp [cyclicCoefficientTermProgram]

/-- Fixed-modulus source-paid coefficient aggregation for one
complete sparse term row. -/
noncomputable def cyclicRowCoefficientAtProgram
    (modulus : ℕ) :
    Program (ℕ × List (ℕ × ℕ)) ℕ
      ColumnTerms N := by
  let column : Program _ ℕ ColumnTerms N :=
    projectFirst N Terms
  let terms : Program _ (List (ℕ × ℕ)) ColumnTerms Terms :=
    projectSecond N Terms
  let contributions : Program _ (List ℕ) ColumnTerms
      (listBitEncoding N) :=
    (retainedWordRow cyclicCoefficientTermProgram).comp
      (column.fanout terms)
  let total : Program _ ℕ ColumnTerms N :=
    naturalListSum.comp contributions
  exact (projectSecond N N).comp
    (naturalDivMod.comp
      (total.fanout (constant ColumnTerms N modulus)))

/-- The row coefficient program sums the coefficients at the column. -/
@[simp] theorem cyclicRowCoefficientAtProgram_run
    (modulus column : ℕ)
    (terms : List (ℕ × ℕ)) :
    (cyclicRowCoefficientAtProgram modulus).run
      (column, terms) =
        rowCoefficientAt modulus column terms := by
  simp [cyclicRowCoefficientAtProgram, rowCoefficientAt]

/-- The numeric aggregate is the matrix coefficient in the cyclic
ring, including cancellation among repeated sparse terms. -/
theorem rowCoefficientAt_cast
    (modulus column : ℕ) (terms : List (ℕ × ℕ)) :
    ((rowCoefficientAt modulus column terms : ℕ) : ZMod modulus) =
      (terms.map fun term =>
        if term.1 = column then (term.2 : ZMod modulus) else 0).sum := by
  simp [rowCoefficientAt, ZMod.natCast_mod, Function.comp_def]

/-- The coefficient of a row at a column is below the modulus. -/
theorem rowCoefficientAt_lt
    (modulus column : ℕ) (terms : List (ℕ × ℕ))
    (hpositive : 0 < modulus) :
    rowCoefficientAt modulus column terms < modulus := by
  exact Nat.mod_lt _ hpositive

/-- Test whether one framed equation has a nonzero aggregated
coefficient in the supplied column. Its right-hand side is retained
in the source encoding but does not enter the test. -/
noncomputable def cyclicRowPivotAtColumnProgram
    (modulus : ℕ) :
    Program (ℕ × NumericRow) Bool
      ColumnRow boolBitEncoding := by
  let column : Program _ ℕ ColumnRow N :=
    projectFirst N Row
  let row : Program _ NumericRow ColumnRow Row :=
    projectSecond N Row
  let terms : Program _ (List (ℕ × ℕ)) ColumnRow Terms :=
    (projectFirst Terms N).comp row
  let coefficient : Program _ ℕ ColumnRow N :=
    (cyclicRowCoefficientAtProgram modulus).comp
      (column.fanout terms)
  let zero : Program _ ℕ ColumnRow N :=
    constant ColumnRow N 0
  exact (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp
    (equal.comp (coefficient.fanout zero))

/-- The row pivot test checks for a nonzero coefficient at the column. -/
@[simp] theorem cyclicRowPivotAtColumnProgram_run
    (modulus column : ℕ) (row : NumericRow) :
    (cyclicRowPivotAtColumnProgram modulus).run
      (column, row) =
        decide (rowCoefficientAt modulus column row.1 ≠ 0) := by
  simp [cyclicRowPivotAtColumnProgram]

/-- First nonzero aggregated row in the selected column. If absent,
return the physical row count, never the binary variable count. -/
noncomputable def cyclicPivotRowAtColumnProgram
    (modulus : ℕ) :
    Program (ℕ × SystemWord) ℕ Input N := by
  let column : Program _ ℕ Input N :=
    projectFirst N sizedSystemEncoding
  let system : Program _ SystemWord Input sizedSystemEncoding :=
    projectSecond N sizedSystemEncoding
  let rows : Program _ (List NumericRow) Input Rows :=
    (projectSecond unaryNatBitEncoding Rows).comp system
  let tests : Program _ (List Bool) Input
      (listBitEncoding boolBitEncoding) :=
    (retainedWordRow (cyclicRowPivotAtColumnProgram modulus)).comp
      (column.fanout rows)
  exact (firstIndexFramedList boolBitEncoding).comp
    ((constant Input boolBitEncoding true).fanout tests)

/-- The pivot row program finds a row with a nonzero coefficient at the column. -/
@[simp] theorem cyclicPivotRowAtColumnProgram_run
    (modulus column : ℕ) (system : SystemWord) :
    (cyclicPivotRowAtColumnProgram modulus).run
      (column, system) =
        (system.2.map fun row =>
          decide (rowCoefficientAt modulus column row.1 ≠ 0)).idxOf
            true := by
  simp [cyclicPivotRowAtColumnProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
