module

public import SymPlGH.Problem.Matching.MatchingGraphNumericPortLookup
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Certified cyclic successor of a numeric left port

Given ordered rows and a numeric `(edge,row,port)` record, the successor
reads the row's port list at `(port+1) mod row arity`. Invalid records use
zero defaults so the program is total on every RawCode word. For a valid
row-port position the result agrees with `Row.nextPort`.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev MatchingGraphNumericPortSuccessor.N := natBitEncoding
open MatchingGraphNumericPortSuccessor
abbrev MatchingGraphNumericPortSuccessor.natRow := listBitEncoding N
abbrev MatchingGraphNumericPortSuccessor.pairN := prodBitEncoding N N
abbrev MatchingGraphNumericPortSuccessor.portRecordEncoding := prodBitEncoding N pairN
abbrev MatchingGraphNumericPortSuccessor.numericRowsEncoding :=
  listBitEncoding numericRowBitEncoding
abbrev nextInputEncoding :=
  prodBitEncoding numericRowsEncoding portRecordEncoding

/-- Total numeric cyclic port successor. -/
def numericNextPortEdge
    (rows : List NumericRow)
    (record : NumericPortRecord) : ℕ :=
  let ports := (rows[record.2.1]?.getD (0, [])).2
  ports[(record.2.2 + 1) % ports.length]?.getD 0

/-- Standard polynomial-time TM2 for cyclic successor from nested framed
rows and one flat port record. -/
noncomputable def numericNextPortEdgeProgram :
    Program (List NumericRow × NumericPortRecord) ℕ
      nextInputEncoding N := by
  let rows : Program _ _ nextInputEncoding
      numericRowsEncoding :=
    projectFirst numericRowsEncoding portRecordEncoding
  let record : Program _ _ nextInputEncoding
      portRecordEncoding :=
    projectSecond numericRowsEncoding portRecordEncoding
  let indices : Program _ _ nextInputEncoding pairN :=
    (projectSecond N pairN).comp record
  let rowIndex : Program _ _ nextInputEncoding N :=
    (projectFirst N N).comp indices
  let portIndex : Program _ _ nextInputEncoding N :=
    (projectSecond N N).comp indices
  let selectedRow : Program _ _ nextInputEncoding
      numericRowBitEncoding :=
    (selectFramedListGetD numericRowBitEncoding
      (0, [])).comp (rowIndex.fanout rows)
  let ports : Program _ _ nextInputEncoding natRow :=
    (projectSecond N natRow).comp selectedRow
  let length : Program _ _ nextInputEncoding N :=
    (lengthFramedList N).comp ports
  let successor_index : Program _ _ nextInputEncoding N :=
    successor.comp portIndex
  let quotientAndRemainder : Program _ _ nextInputEncoding
      (prodBitEncoding N N) :=
    naturalDivMod.comp
      (successor_index.fanout length)
  let remainder : Program _ _ nextInputEncoding N :=
    (projectSecond N N).comp quotientAndRemainder
  exact (selectFramedListGetD N 0).comp
    (remainder.fanout ports)

/-- Running `numericNextPortEdgeProgram` on `(rows, record)` returns `numericNextPortEdge rows
    record`. -/
@[simp] theorem numericNextPortEdgeProgram_run
    (rows : List NumericRow)
    (record : NumericPortRecord) :
    numericNextPortEdgeProgram.run
        (rows, record) =
      numericNextPortEdge rows record := by
  simp [numericNextPortEdgeProgram,
    numericNextPortEdge]

/-- On an actual left row-port position, the numeric successor is the
edge named by the next port in that row's cyclic order. -/
theorem numericNextPortEdge_rawRows
    {edges : ℕ} (rows : List (Row edges))
    (position : SymPlGH.Bridge.RowPort rows) :
    numericNextPortEdge
        (rows.map Row.toNumeric)
        ((SymPlGH.Bridge.edgeAt rows position).val,
          (position.1.val, position.2.val)) =
      ((rows.get position.1).nextPort position.2).val := by
  rcases position with ⟨row, port⟩
  simp [numericNextPortEdge, Row.toNumeric,
    Row.nextPort]
  have hpos :
      (port.val + 1) % (rows[row.val]).ports.length <
        (rows[row.val]).ports.length :=
    Nat.mod_lt _ (Nat.zero_lt_of_lt port.isLt)
  rw [List.getElem?_eq_getElem hpos]
  rfl

end SymPlGH.Problem.Matching
