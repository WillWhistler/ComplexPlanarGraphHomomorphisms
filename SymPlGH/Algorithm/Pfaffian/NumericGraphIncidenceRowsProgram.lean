module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityRowsMachine
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Boolean incidence rows from a numeric graph code

The graph input carries its vertex count in unary and its labelled edge
occurrences in a framed list. Every vertex generates one Boolean row, with
one coefficient per edge. Loops cancel in the endpoint XOR.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev NumericGraphIncidenceRowsProgram.N := natBitEncoding
open NumericGraphIncidenceRowsProgram
abbrev NumericGraphIncidenceRowsProgram.U := unaryNatBitEncoding
abbrev NumericGraphIncidenceRowsProgram.B := boolBitEncoding
abbrev NumericGraphIncidenceRowsProgram.LB := listBitEncoding B
abbrev NumericGraphIncidenceRowsProgram.E := prodBitEncoding N N
abbrev LE_numericGraphIncidenceRowsProgram := listBitEncoding E
abbrev NumericGraphIncidenceRowsProgram.G := prodBitEncoding U LE_numericGraphIncidenceRowsProgram
private abbrev R := prodBitEncoding LB B
private abbrev LR := listBitEncoding R
abbrev NumericGraphIncidenceRowsProgram.Rows := listBitEncoding LB

/-- The numeric graph's ordered endpoint-incidence rows. -/
def numericGraphIncidenceRows
    (vertices : ℕ) (edges : List (ℕ × ℕ)) :
    List (List Bool) :=
  (numericIncidenceRows (List.replicate vertices false) edges).map
    Prod.fst

/-- The incidence rows of a numeric graph list, for each vertex in order, the incidence bit of that
    vertex on each edge. -/
theorem numericGraphIncidenceRows_eq_ofFn
    (vertices : ℕ) (edges : List (ℕ × ℕ)) :
    numericGraphIncidenceRows vertices edges =
      List.ofFn (fun vertex : Fin vertices =>
        edges.map (numericIncidenceBit vertex.val)) := by
  simp [numericGraphIncidenceRows, numericIncidenceRows,
    List.mapIdx_eq_ofFn, List.map_ofFn,
    numericIncidenceRow, Function.comp_def]

/-- A standard two-tape polynomial-time writer for all Boolean incidence
rows of a numeric graph with unary-paid vertex count. -/
noncomputable def numericGraphIncidenceRowsProgram :
    Program (ℕ × List (ℕ × ℕ)) (List (List Bool)) G Rows := by
  let vertices := projectFirst U LE_numericGraphIncidenceRowsProgram
  let edges := projectSecond U LE_numericGraphIncidenceRowsProgram
  let targets :=
    (mapFramedList (constant unitBitEncoding B false)).comp
      unaryMarkers
  let parityRows := numericIncidenceRowsProgram.comp
    ((targets.comp vertices).fanout edges)
  let coefficients := mapFramedList (projectFirst LB B)
  exact (coefficients.comp parityRows).transport
    (fun input => numericGraphIncidenceRows input.1 input.2)
    (by
      rintro ⟨vertexCount, edgeTable⟩
      simp [numericGraphIncidenceRows, targets, vertices,
        edges, parityRows, coefficients, unaryMarkers])

/-- The incidence rows program computes the incidence rows of a numeric graph. -/
@[simp] theorem numericGraphIncidenceRowsProgram_run
    (vertices : ℕ) (edges : List (ℕ × ℕ)) :
    numericGraphIncidenceRowsProgram.run (vertices, edges) =
      numericGraphIncidenceRows vertices edges := rfl

end SymPlGH.Algorithm.Pfaffian
