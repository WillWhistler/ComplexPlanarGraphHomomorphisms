module

public import SymPlGH.Problem.Counting.CountingRawGateClausesProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Physical parser and Tseitin writer for one numeric gate row

The raw circuit format stores each gate as a framed list of naturals.
This program selects its three fields, dispatches on the gate tag, and
prints the local clauses. Its correctness theorem is restricted to the
five well-formed rows produced by the typed circuit encoding.
-/

@[expose] public section

namespace SymPlGH.Problem.RawGateRowProgram

open scoped Classical
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open RawGateClausesProgram

abbrev NatPair_countingRawGateRowProgram :=
  prodBitEncoding natBitEncoding natBitEncoding
abbrev CountingRawGateRowProgram.NatList := listBitEncoding natBitEncoding
open CountingRawGateRowProgram
abbrev CountingRawGateRowProgram.RowInput := prodBitEncoding NatPair_countingRawGateRowProgram NatList
abbrev NatTriple_countingRawGateRowProgram := prodBitEncoding NatPair_countingRawGateRowProgram natBitEncoding
abbrev NatQuad_countingRawGateRowProgram := prodBitEncoding NatTriple_countingRawGateRowProgram natBitEncoding
abbrev Literal_countingRawGateRowProgram := prodBitEncoding natBitEncoding boolBitEncoding
abbrev Clause_countingRawGateRowProgram := listBitEncoding Literal_countingRawGateRowProgram
abbrev Clauses_countingRawGateRowProgram := listBitEncoding Clause_countingRawGateRowProgram

noncomputable def CountingRawGateRowProgram.base :
    Program ((ℕ × ℕ) × List ℕ) (ℕ × ℕ)
      RowInput NatPair_countingRawGateRowProgram :=
  projectFirst NatPair_countingRawGateRowProgram NatList

noncomputable def CountingRawGateRowProgram.row :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      RowInput NatList :=
  projectSecond NatPair_countingRawGateRowProgram NatList

/-- Read a field of the framed row, defaulting to zero outside it. -/
noncomputable def field (offset : ℕ) :
    Program ((ℕ × ℕ) × List ℕ) ℕ
      RowInput natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    ((constant RowInput natBitEncoding offset).fanout row)

noncomputable def CountingRawGateRowProgram.triple :
    Program ((ℕ × ℕ) × List ℕ) ((ℕ × ℕ) × ℕ)
      RowInput NatTriple_countingRawGateRowProgram :=
  base.fanout (field 1)

noncomputable def CountingRawGateRowProgram.quad :
    Program ((ℕ × ℕ) × List ℕ)
      (((ℕ × ℕ) × ℕ) × ℕ)
      RowInput NatQuad_countingRawGateRowProgram :=
  triple.fanout (field 2)

noncomputable def tagIs (tag : ℕ) :
    Program ((ℕ × ℕ) × List ℕ) Bool
      RowInput boolBitEncoding :=
  equal.comp
    ((field 0).fanout
      (constant RowInput natBitEncoding tag))

noncomputable def CountingRawGateRowProgram.choose
    (condition : Program ((ℕ × ℕ) × List ℕ) Bool
      RowInput boolBitEncoding)
    (whenTrue whenFalse :
      Program ((ℕ × ℕ) × List ℕ)
        (List (List (ℕ × Bool)))
        RowInput Clauses_countingRawGateRowProgram) :
    Program ((ℕ × ℕ) × List ℕ)
      (List (List (ℕ × Bool)))
      RowInput Clauses_countingRawGateRowProgram :=
  (selectByBool Clauses_countingRawGateRowProgram).comp
    (condition.fanout (whenTrue.fanout whenFalse))

/-- The complete local physical writer. It is total on arbitrary
numeric rows. Correctness against `rawGateClauses` is proved for the
five rows produced by typed circuits. -/
noncomputable def clauses :
    Program ((ℕ × ℕ) × List ℕ)
      (List (List (ℕ × Bool)))
      RowInput Clauses_countingRawGateRowProgram :=
  choose (tagIs 0) (falseClauses.comp triple)
    (choose (tagIs 1) (trueClauses.comp triple)
      (choose (tagIs 2) (RawGateClausesProgram.clauses.comp triple)
        (choose (tagIs 3) (negClauses.comp triple)
          (choose (tagIs 4) (conjClauses.comp quad)
            (constant RowInput Clauses_countingRawGateRowProgram [])))))

/-- The field program reads a gate field. -/
@[simp] theorem field_run
    (offset inputs index : ℕ) (values : List ℕ) :
    (field offset).run ((inputs, index), values) =
      values[offset]?.getD 0 := by
  simp [field, row]

/-- On a constant `false` gate row, the clause program returns the raw gate clauses of that row. -/
@[simp] theorem clauses_false
    (inputs index : ℕ) :
    clauses.run ((inputs, index), [0, 0, 0]) =
      rawGateClauses inputs index [0, 0, 0] := by
  simp [clauses, choose, tagIs, triple, base]

/-- On a constant `true` gate row, the clause program returns the raw gate clauses of that row. -/
@[simp] theorem clauses_true
    (inputs index : ℕ) :
    clauses.run ((inputs, index), [1, 0, 0]) =
      rawGateClauses inputs index [1, 0, 0] := by
  simp [clauses, choose, tagIs, triple, base]

/-- On an input gate row, the clause program returns the raw gate clauses of that row. -/
@[simp] theorem clauses_input
    (inputs index external : ℕ) :
    clauses.run ((inputs, index), [2, external, 0]) =
      rawGateClauses inputs index [2, external, 0] := by
  simp [clauses, choose, tagIs, triple, base]

/-- On a negation gate row `[3, prior, 0]`, the clause program returns the raw gate clauses of that
    row. -/
@[simp] theorem clauses_neg
    (inputs index prior : ℕ) :
    clauses.run ((inputs, index), [3, prior, 0]) =
      rawGateClauses inputs index [3, prior, 0] := by
  simp [clauses, choose, tagIs, triple, base]

/-- On a conjunction gate row, the clause program returns the raw gate clauses of that row. -/
@[simp] theorem clauses_conj
    (inputs index first second : ℕ) :
    clauses.run ((inputs, index), [4, first, second]) =
      rawGateClauses inputs index [4, first, second] := by
  simp [clauses, choose, tagIs, quad, triple, base]

/-- Every typed circuit gate is printed exactly as its numeric
Tseitin row. -/
theorem clauses_typed_gate {inputs gates : ℕ}
    (circuit : SequentialBooleanCircuit inputs gates)
    (index : Fin gates) :
    clauses.run ((inputs, index.val),
      (circuit.gate index).rawWord) =
      rawGateClauses inputs index.val
        (circuit.gate index).rawWord := by
  cases circuit.gate index with
  | falseGate => simp [SequentialBooleanGate.rawWord]
  | trueGate => simp [SequentialBooleanGate.rawWord]
  | input external => simp [SequentialBooleanGate.rawWord]
  | neg prior => simp [SequentialBooleanGate.rawWord]
  | conj first second => simp [SequentialBooleanGate.rawWord]

end SymPlGH.Problem.RawGateRowProgram
