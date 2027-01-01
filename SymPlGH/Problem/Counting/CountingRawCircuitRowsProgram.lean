module

public import SymPlGH.Problem.Counting.CountingRawGateRowProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Physical indexed circuit-row clause writer

The physical row enumerator generates gate indices from frame positions.
The retained input count supplies the variable offset to each local
gate writer. Flattening joins the resulting clause blocks in gate order.
-/

@[expose] public section

namespace SymPlGH.Problem.RawCircuitRowsProgram

open scoped Classical
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

abbrev CountingRawCircuitRowsProgram.NatList := listBitEncoding natBitEncoding
open CountingRawCircuitRowsProgram
abbrev CountingRawCircuitRowsProgram.Rows := listBitEncoding NatList
abbrev CountingRawCircuitRowsProgram.Literal := prodBitEncoding natBitEncoding boolBitEncoding
abbrev CountingRawCircuitRowsProgram.Clause := listBitEncoding Literal
abbrev CountingRawCircuitRowsProgram.Clauses := listBitEncoding Clause

noncomputable def indexedRow :
    Program (ℕ × (ℕ × List ℕ))
      (List (List (ℕ × Bool)))
      (prodBitEncoding natBitEncoding
        (prodBitEncoding natBitEncoding NatList))
      Clauses :=
  RawGateRowProgram.clauses.comp
    (associateLeftProduct natBitEncoding natBitEncoding NatList)

/-- Print all local clauses for the supplied numeric circuit rows.
The value of this program is total, while its exact agreement with
`rawCircuitCNF` is used only for typed gate rows. -/
noncomputable def clauses :
    Program (ℕ × List (List ℕ))
      (List (List (ℕ × Bool)))
      (prodBitEncoding natBitEncoding Rows)
      Clauses :=
  (flattenFramedList Clause).comp
    ((retainedWordRow indexedRow).comp
      ((enumerateFramedList NatList).mapSecond
        natBitEncoding))

/-- The rows program writes the Tseitin clauses of each indexed gate row. -/
@[simp] theorem clauses_run
    (inputs : ℕ) (rows : List (List ℕ)) :
    clauses.run (inputs, rows) =
      (rows.mapIdx fun index row =>
        RawGateRowProgram.clauses.run
          ((inputs, index), row)).flatten := by
  simp [clauses, indexedRow, List.mapIdx_eq_ofFn, List.map_ofFn,
    associateLeftProduct, Function.comp_def]

/-- On an actual typed circuit, the physical row writer agrees with
the numeric Tseitin compiler before its final output unit clause. -/
theorem clauses_typed_circuit {inputs gates : ℕ}
    (circuit : SequentialBooleanCircuit inputs gates) :
    clauses.run (inputs, circuit.rawGateRows) =
      (circuit.rawGateRows.mapIdx fun index row =>
        rawGateClauses inputs index row).flatten := by
  simp [clauses_run, SequentialBooleanCircuit.rawGateRows,
    List.mapIdx_eq_ofFn,
    RawGateRowProgram.clauses_typed_gate]

end SymPlGH.Problem.RawCircuitRowsProgram
