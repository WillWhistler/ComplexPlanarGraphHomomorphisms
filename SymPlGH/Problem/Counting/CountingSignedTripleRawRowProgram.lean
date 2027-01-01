module

public import SymPlGH.Problem.Counting.CountingSignedTriplePositiveNumeric
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed extraction of ordered signed triples

The source parser supplies canonically framed raw literal rows. This
program physically selects their first three occurrences. It is total on
arbitrary rows; agreement with the signed-triple view is asserted only
for the exact-width source class.
-/

@[expose] public section

namespace SymPlGH.Problem.SignedTripleRawRowProgram

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SignedTriplePositiveNumeric

abbrev LiteralEncoding :=
  prodBitEncoding natBitEncoding boolBitEncoding
abbrev CountingSignedTripleRawRowProgram.RowEncoding := listBitEncoding LiteralEncoding
open CountingSignedTripleRawRowProgram
abbrev CountingSignedTripleRawRowProgram.TripleEncoding :=
  prodBitEncoding LiteralEncoding
    (prodBitEncoding LiteralEncoding LiteralEncoding)

/-- The first three literals of a row as a triple. -/
def rawTriple (row : List RawLiteral) : RawTriple :=
  (row[0]?.getD (0, false),
    row[1]?.getD (0, false),
    row[2]?.getD (0, false))

/-- The polynomial-time program sending `row` to `row[offset]?.getD (0, false)`. -/
noncomputable def field (offset : ℕ) :
    Program (List RawLiteral) RawLiteral
      RowEncoding LiteralEncoding :=
  (selectFramedListGetD LiteralEncoding (0, false)).comp
    ((constant RowEncoding natBitEncoding offset).fanout
      (Program.identity RowEncoding))

/-- The field program reads a row field. -/
@[simp] theorem field_run (offset : ℕ)
    (row : List RawLiteral) :
    (field offset).run row = row[offset]?.getD (0, false) := rfl

/-- The polynomial-time program sending `row` to `rawTriple row`. -/
noncomputable def triple :
    Program (List RawLiteral) RawTriple
      RowEncoding TripleEncoding :=
  (field 0).fanout ((field 1).fanout (field 2))

/-- `triple` computes `rawTriple`. -/
@[simp] theorem triple_run (row : List RawLiteral) :
    triple.run row = rawTriple row := rfl

/-- The polynomial-time program sending `source` to `source.map rawTriple`. -/
noncomputable def rows :
    Program (List (List RawLiteral)) (List RawTriple)
      (listBitEncoding RowEncoding)
      (listBitEncoding TripleEncoding) :=
  mapFramedList triple

/-- The rows program extracts the ordered signed triple of each clause. -/
@[simp] theorem rows_run (source : List (List RawLiteral)) :
    rows.run source = source.map rawTriple := by
  simp [rows, rawTriple]

/-- The triple program computes the erased triple of a clause. -/
theorem triple_typed (formula : ThreeCNF.ExactThreeCNF)
    (index : Fin formula.formula.clauses.length) :
    triple.run
      ((formula.formula.clauses.get index).map ThreeCNF.rawLiteral) =
        eraseTriple (formula.clauseTriple index) := by
  rw [triple_run, formula.clauseTriple_eq_list index]
  rfl

/-- On the raw clauses of an exact three-CNF formula, the rows program returns the erased triples
    of its signed triple view. -/
theorem rows_typed (formula : ThreeCNF.ExactThreeCNF) :
    rows.run (formula.formula.clauses.map
        (List.map ThreeCNF.rawLiteral)) =
      formula.signedTripleView.clauses.map eraseTriple := by
  rw [rows_run]
  simp only [ThreeCNF.ExactThreeCNF.signedTripleView,
    List.map_ofFn, List.map_map]
  rw [← List.ofFn_getElem_eq_map]
  congr 1
  funext index
  exact triple_typed formula index

end SymPlGH.Problem.SignedTripleRawRowProgram
