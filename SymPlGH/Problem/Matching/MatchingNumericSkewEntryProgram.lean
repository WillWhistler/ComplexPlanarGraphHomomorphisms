module

public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Algorithm.Pfaffian.EdgeExpansion

/-!
# One encoded edge contribution to a skew adjacency cell

Vertex identifiers are binary naturals; edge records contain their two
endpoints and one value in the fixed presented field. This is the local
machine from which a variable-size skew adjacency table is assembled.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

/-- The physical edge record: source, target, exact weight. -/
abbrev NumericWeightedEdge (K : Type) :=
  (ℕ × ℕ) × K

/-- The contribution of an edge to a cell: its weight, its negated weight in the reversed cell,
    zero otherwise. -/
def numericSkewEdgeTerm
    {K : Type} [AddGroup K]
    (cell : ℕ × ℕ)
    (edge : NumericWeightedEdge K) : K :=
  if cell.1 = edge.1.1 ∧ cell.2 = edge.1.2 then edge.2
  else if cell.1 = edge.1.2 ∧ cell.2 = edge.1.1 then -edge.2
  else 0

abbrev MatchingNumericSkewEntryProgram.N := natBitEncoding
open MatchingNumericSkewEntryProgram
abbrev MatchingNumericSkewEntryProgram.NN := prodBitEncoding N N
noncomputable abbrev MatchingNumericSkewEntryProgram.edgeEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN P.bitEncoding
noncomputable abbrev MatchingNumericSkewEntryProgram.entryInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN (edgeEncoding P)

/-- Standard two-tape polynomial-time contribution of one edge to one
matrix cell. Endpoint equality is tested on canonical binary naturals. -/
noncomputable def numericSkewEdgeTermProgram
    {d : ℕ} (P : Presentation d) :
    Program ((ℕ × ℕ) × NumericWeightedEdge P.K) P.K
      (entryInputEncoding P) P.bitEncoding := by
  let cell : Program _ _ (entryInputEncoding P) NN :=
    projectFirst NN (edgeEncoding P)
  let edge : Program _ _ (entryInputEncoding P)
      (edgeEncoding P) :=
    projectSecond NN (edgeEncoding P)
  let row : Program _ _ (entryInputEncoding P) N :=
    (projectFirst N N).comp cell
  let column : Program _ _ (entryInputEncoding P) N :=
    (projectSecond N N).comp cell
  let endpoints : Program _ _ (entryInputEncoding P) NN :=
    (projectFirst NN P.bitEncoding).comp edge
  let source : Program _ _ (entryInputEncoding P) N :=
    (projectFirst N N).comp endpoints
  let target : Program _ _ (entryInputEncoding P) N :=
    (projectSecond N N).comp endpoints
  let weight : Program _ _ (entryInputEncoding P)
      P.bitEncoding :=
    (projectSecond NN P.bitEncoding).comp edge
  let conjunction : Program (Bool × Bool) Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding
      (fun flags => flags.1 && flags.2)
  let forward : Program _ _ (entryInputEncoding P)
      boolBitEncoding :=
    conjunction.comp
      ((equal.comp (row.fanout source)).fanout
        (equal.comp (column.fanout target)))
  let reverse : Program _ _ (entryInputEncoding P)
      boolBitEncoding :=
    conjunction.comp
      ((equal.comp (row.fanout target)).fanout
        (equal.comp (column.fanout source)))
  let zero : Program _ _ (entryInputEncoding P)
      P.bitEncoding :=
    constant (entryInputEncoding P) P.bitEncoding 0
  let negative : Program _ _ (entryInputEncoding P)
      P.bitEncoding :=
    P.negationProgram.comp weight
  let reverseValue : Program _ _ (entryInputEncoding P)
      P.bitEncoding :=
    (selectByBool P.bitEncoding).comp
      (reverse.fanout (negative.fanout zero))
  exact ((selectByBool P.bitEncoding).comp
    (forward.fanout (weight.fanout reverseValue))).transport
      (fun input => numericSkewEdgeTerm input.1 input.2)
      (by
        intro input
        rcases input with ⟨⟨rowNum, columnNum⟩,
          ⟨⟨sourceNum, targetNum⟩, edgeWeight⟩⟩
        simp [cell, edge, row, column, endpoints,
          source, target, weight, conjunction,
          forward, reverse, zero, negative,
          reverseValue, numericSkewEdgeTerm,
          Bool.and_eq_true])

/-- Running `numericSkewEdgeTermProgram` on `(cell, edge)` returns `numericSkewEdgeTerm cell edge`. -/
@[simp] theorem numericSkewEdgeTermProgram_run
    {d : ℕ} (P : Presentation d)
    (cell : ℕ × ℕ)
    (edge : NumericWeightedEdge P.K) :
    (numericSkewEdgeTermProgram P).run (cell, edge) =
      numericSkewEdgeTerm cell edge :=
  rfl

/-- Numeric records agree with the proof-side single-edge matrix entry
when their identifiers are the actual finite vertex indices. -/
theorem numericSkewEdgeTerm_finEdge
    {K : Type} [AddGroup K]
    {n : ℕ} (edge : Edge K n)
    (row column : Fin n) :
    numericSkewEdgeTerm (row.val, column.val)
      ((edge.source.val, edge.target.val), edge.weight) =
        edgeEntry edge row column := by
  simp only [numericSkewEdgeTerm, edgeEntry,
    Fin.ext_iff]

end SymPlGH.Problem.Matching
