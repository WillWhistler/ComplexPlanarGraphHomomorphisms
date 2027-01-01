module

public import SymPlGH.Problem.Medial.MedialIsingSquareOneProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural

/-!
# Degree of a vertex in a numeric graph edge row

The two endpoint scans count a loop twice. Both scans are physical
framed-list machines, so a vertex's degree has a source-paid standard
TM2 implementation independent of any planar promise.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Complexity.Structured

abbrev NumericGraphDegreeProgram.N := SymPlGH.natBitEncoding
open NumericGraphDegreeProgram
abbrev NumericGraphDegreeProgram.NN := SymPlGH.prodBitEncoding N N
abbrev NumericGraphDegreeProgram.Row := SymPlGH.listBitEncoding NN
abbrev NumericGraphDegreeProgram.B := SymPlGH.boolBitEncoding
private abbrev BL := SymPlGH.listBitEncoding B
abbrev NumericGraphDegreeProgram.Client := SymPlGH.prodBitEncoding N Row
abbrev NumericGraphDegreeProgram.Cell := SymPlGH.prodBitEncoding N NN

/-- The incidence degree read directly from the edge-occurrence row. -/
def numericGraphVertexDegree
    (edges : List (ℕ × ℕ)) (vertex : ℕ) : ℕ :=
  (edges.filter fun edge => decide (edge.1 = vertex)).length +
    (edges.filter fun edge => decide (edge.2 = vertex)).length

noncomputable def firstEndpointEqualProgram :
    Program (ℕ × (ℕ × ℕ)) Bool Cell B :=
  equal.comp
    ((projectFirst N NN).fanout
      ((projectFirst N N).comp (projectSecond N NN)))

@[simp] theorem firstEndpointEqualProgram_run
    (vertex first second : ℕ) :
    firstEndpointEqualProgram.run (vertex, (first, second)) =
      decide (vertex = first) := rfl

noncomputable def secondEndpointEqualProgram :
    Program (ℕ × (ℕ × ℕ)) Bool Cell B :=
  equal.comp
    ((projectFirst N NN).fanout
      ((projectSecond N N).comp (projectSecond N NN)))

@[simp] theorem secondEndpointEqualProgram_run
    (vertex first second : ℕ) :
    secondEndpointEqualProgram.run (vertex, (first, second)) =
      decide (vertex = second) := rfl

noncomputable def firstIncidenceCountProgram :
    Program (ℕ × List (ℕ × ℕ)) ℕ Client N :=
  (lengthFramedList B).comp
    ((filterFramedList (Program.identity B)).comp
      (retainedWordRow firstEndpointEqualProgram))

noncomputable def secondIncidenceCountProgram :
    Program (ℕ × List (ℕ × ℕ)) ℕ Client N :=
  (lengthFramedList B).comp
    ((filterFramedList (Program.identity B)).comp
      (retainedWordRow secondEndpointEqualProgram))

/-- The checked source-paid degree program, including both ends of
each loop and every parallel edge occurrence. -/
noncomputable def numericGraphVertexDegreeProgram :
    Program (ℕ × List (ℕ × ℕ)) ℕ Client N :=
  add.comp
    (firstIncidenceCountProgram.fanout
      secondIncidenceCountProgram)

private theorem count_true_map {α : Type}
    (predicate : α → Bool) (entries : List α) :
    ((entries.map predicate).filter id).length =
      (entries.filter predicate).length := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      cases h : predicate entry <;>
        simp [h, ih]

/-- Running `numericGraphVertexDegreeProgram` on `(vertex, edges)` returns
    `numericGraphVertexDegree edges vertex`. -/
@[simp] theorem numericGraphVertexDegreeProgram_run
    (vertex : ℕ) (edges : List (ℕ × ℕ)) :
    numericGraphVertexDegreeProgram.run (vertex, edges) =
      numericGraphVertexDegree edges vertex := by
  simp only [numericGraphVertexDegreeProgram,
    firstIncidenceCountProgram,
    secondIncidenceCountProgram,
    Program.comp_run, Program.fanout_run,
    add_run, lengthFramedList_run,
    filterFramedList_run, retainedWordRow_run]
  change
    ((edges.map (fun edge => decide (vertex = edge.1))).filter id).length +
      ((edges.map (fun edge => decide (vertex = edge.2))).filter id).length =
      numericGraphVertexDegree edges vertex
  simp [numericGraphVertexDegree, count_true_map, eq_comm]

end SymPlGH.Medial
