module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanColumn
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityBasis
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid dense Boolean parity rows

Each sparse fixed-cyclic row over `ZMod 2` is printed as a Boolean
coefficient row of the physical variable width. The compiler scans
the complete term list for each unary-paid variable position and
preserves repeated-term parity.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev FiniteNetworkCyclicSizedBooleanRows.N := natBitEncoding
open FiniteNetworkCyclicSizedBooleanRows
abbrev B_finiteNetworkCyclicSizedBooleanRows := boolBitEncoding
abbrev FiniteNetworkCyclicSizedBooleanRows.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicSizedBooleanRows.Terms := listBitEncoding Pair
abbrev FiniteNetworkCyclicSizedBooleanRows.Equation := prodBitEncoding Terms N
private abbrev Equations := listBitEncoding Equation
abbrev BooleanRow := prodBitEncoding
  (listBitEncoding B_finiteNetworkCyclicSizedBooleanRows) B_finiteNetworkCyclicSizedBooleanRows
abbrev BooleanRows := listBitEncoding BooleanRow

/-- Dense Boolean row represented by one sparse numeric equation. -/
def sparseBooleanRow (count : ℕ)
    (row : List (ℕ × ℕ) × ℕ) : BoolParityRow :=
  ((List.range count).map fun index =>
    sparseColumnBit index row.1,
    decide (row.2 = 1))

noncomputable def sparseColumnBitClient :
    Program (List (ℕ × ℕ) × ℕ) Bool
      (prodBitEncoding Terms N) B_finiteNetworkCyclicSizedBooleanRows :=
  sparseColumnBitProgram.comp
    (swapProduct Terms N)

@[simp] theorem sparseColumnBitClient_run
    (terms : List (ℕ × ℕ)) (index : ℕ) :
    sparseColumnBitClient.run (terms, index) =
      sparseColumnBit index terms := by
  simp [sparseColumnBitClient]

/-- Costed conversion of one sparse numeric equation to a dense
Boolean parity row. -/
noncomputable def sparseBooleanRowProgram :
    Program (ℕ × (List (ℕ × ℕ) × ℕ))
      BoolParityRow
      (prodBitEncoding unaryNatBitEncoding Equation)
      BooleanRow := by
  let In := prodBitEncoding unaryNatBitEncoding Equation
  let count : Program _ ℕ In unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Equation
  let row : Program _ (List (ℕ × ℕ) × ℕ) In
      Equation :=
    projectSecond unaryNatBitEncoding Equation
  let terms : Program _ (List (ℕ × ℕ)) In Terms :=
    (projectFirst Terms N).comp row
  let indices : Program _ (List ℕ) In
      (listBitEncoding N) :=
    unaryRange.comp count
  let coefficientBits : Program _ (List Bool) In
      (listBitEncoding B_finiteNetworkCyclicSizedBooleanRows) :=
    (retainedWordRow sparseColumnBitClient).comp
      (terms.fanout indices)
  let target : Program _ ℕ In N :=
    (projectSecond Terms N).comp row
  let one : Program _ ℕ In N :=
    constant In N 1
  let targetBit : Program _ Bool In B_finiteNetworkCyclicSizedBooleanRows :=
    equal.comp (target.fanout one)
  exact coefficientBits.fanout targetBit

/-- The Boolean row program computes the dense Boolean row. -/
@[simp] theorem sparseBooleanRowProgram_run
    (count : ℕ) (row : List (ℕ × ℕ) × ℕ) :
    sparseBooleanRowProgram.run (count, row) =
      sparseBooleanRow count row := by
  simp [sparseBooleanRowProgram,
    sparseBooleanRow, sparseColumnBitClient_run]

/-- Source-paid conversion of a complete dimension-paid cyclic
system to full-width Boolean parity rows. -/
noncomputable def cyclicSizedBooleanRowsProgram :
    Program SystemWord (List BoolParityRow)
      sizedSystemEncoding BooleanRows :=
  retainedWordRow sparseBooleanRowProgram

/-- The Boolean rows program converts a system into Boolean parity rows. -/
@[simp] theorem cyclicSizedBooleanRowsProgram_run
    (system : SystemWord) :
    cyclicSizedBooleanRowsProgram.run system =
      system.2.map (sparseBooleanRow system.1) := by
  simp [cyclicSizedBooleanRowsProgram]
  rw [retainedWordRow_run]
  simp

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
