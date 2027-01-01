module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSmithContract
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicLinearRows
public import Mathlib.Tactic

/-!
# Costed dense-matrix to Smith-system compiler

A dimension-paid dense numeric matrix, with one target per row, is
compiled to the sparse equation format of the fixed cyclic Smith
solver. Each output coefficient retains its physical column index.
For canonical `ZMod 4` matrix words, the result is exactly the system
used by the mod-four matrix semantics adapter.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicDenseMatrixCompiler.N := natBitEncoding
open FiniteNetworkCyclicDenseMatrixCompiler
abbrev FiniteNetworkCyclicDenseMatrixCompiler.U := unaryNatBitEncoding
abbrev FiniteNetworkCyclicDenseMatrixCompiler.NL := listBitEncoding N
abbrev FiniteNetworkCyclicDenseMatrixCompiler.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicDenseMatrixCompiler.Terms := listBitEncoding Pair
abbrev FiniteNetworkCyclicDenseMatrixCompiler.Row := prodBitEncoding NL N
abbrev FiniteNetworkCyclicDenseMatrixCompiler.Rows := listBitEncoding Row
abbrev OutputRow := prodBitEncoding Terms N
private abbrev OutputRows := listBitEncoding OutputRow
abbrev FiniteNetworkCyclicDenseMatrixCompiler.Input := prodBitEncoding U Rows

/-- Index every coefficient in one dense equation row. -/
def denseMatrixSmithRow (row : List ℕ × ℕ) : List (ℕ × ℕ) × ℕ :=
  (row.1.mapIdx fun index coefficient => (index, coefficient), row.2)

/-- Costed framed enumeration of one dense equation row. -/
noncomputable def denseMatrixSmithRowProgram :
    Program (List ℕ × ℕ) (List (ℕ × ℕ) × ℕ) Row OutputRow := by
  let coefficients : Program _ (List ℕ) Row NL := projectFirst NL N
  let target : Program _ ℕ Row N := projectSecond NL N
  let terms := (enumerateFramedList N).comp coefficients
  exact terms.fanout target

/-- The row program preserves the target and prints indexed coefficients. -/
@[simp] theorem denseMatrixSmithRowProgram_run (row : List ℕ × ℕ) :
    denseMatrixSmithRowProgram.run row = denseMatrixSmithRow row := by
  simp [denseMatrixSmithRowProgram, denseMatrixSmithRow,
    List.mapIdx]

/-- Sparse Smith system associated with a dense numeric table. -/
def denseMatrixSmithSystem (input : ℕ × List (List ℕ × ℕ)) : SystemWord :=
  (input.1, input.2.map denseMatrixSmithRow)

/-- Costed compiler for a dimension-paid dense numeric system. -/
noncomputable def denseMatrixSmithSystemProgram :
    Program (ℕ × List (List ℕ × ℕ)) SystemWord
      Input sizedSystemEncoding := by
  let width : Program _ ℕ Input U := projectFirst U Rows
  let rows : Program _ (List (List ℕ × ℕ)) Input Rows :=
    projectSecond U Rows
  let transformed := (mapFramedList denseMatrixSmithRowProgram).comp rows
  exact width.fanout transformed

/-- The system program prints precisely the indexed dense rows. -/
@[simp] theorem denseMatrixSmithSystemProgram_run
    (input : ℕ × List (List ℕ × ℕ)) :
    denseMatrixSmithSystemProgram.run input =
      denseMatrixSmithSystem input := by
  simp [denseMatrixSmithSystemProgram, denseMatrixSmithSystem]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
