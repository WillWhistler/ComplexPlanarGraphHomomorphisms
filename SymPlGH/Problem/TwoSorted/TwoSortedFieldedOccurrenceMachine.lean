module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedValue
public import PlanarHom.ListIndexMachines
public import PlanarHom.ListContextMachines
public import PlanarHom.ListFlattenMachines
public import PlanarHom.BinaryArithmetic

/-!
# Costed emission of vertex-indexed unary occurrences

Each row index is an actual vertex number, and each entry in a row is
one field occurrence. The two offsets place rows and labels in the
appropriate shore blocks. The output retains repetitions and row order.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.FieldedOccurrenceMachine

open PlanarHom.Complexity
open PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives

abbrev TwoSortedFieldedOccurrenceMachine.N := BitEncoding.nat
open TwoSortedFieldedOccurrenceMachine
abbrev TwoSortedFieldedOccurrenceMachine.Pair := N.prod N
abbrev TwoSortedFieldedOccurrenceMachine.Row := N.list
abbrev TwoSortedFieldedOccurrenceMachine.Rows := Row.list
private abbrev Item := Row.prod N
private abbrev RowInput := Pair.prod Item
abbrev TwoSortedFieldedOccurrenceMachine.Input := Pair.prod Rows

/-- The unary occurrences of a vertex row, shifted by the vertex and label offsets. -/
def rowOccurrences (offsets : ℕ × ℕ)
    (row : List ℕ × ℕ) : List (ℕ × ℕ) :=
  row.1.map fun label =>
    (offsets.1 + row.2, offsets.2 + label)

/-- The unary occurrences of all vertex rows. -/
def occurrences (offsets : ℕ × ℕ)
    (rows : List (List ℕ)) : List (ℕ × ℕ) :=
  rows.zipIdx.flatMap (rowOccurrences offsets)

private theorem zipIdx_ofFn {α : Type} {n : ℕ}
    (f : Fin n → α) :
    (List.ofFn f).zipIdx =
      List.ofFn (fun index : Fin n => (f index, index.val)) := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp only [List.getElem_zipIdx, List.getElem_ofFn]
    simp

/-- Indexed source rows are the same occurrence sequence as a typed
vertex-indexed family of mark lists. -/
theorem occurrences_ofFn {n m : ℕ}
    (vertexOffset labelOffset : ℕ)
    (marks : Fin n → List (Fin m)) :
    occurrences (vertexOffset, labelOffset)
      (List.ofFn (fun vertex => (marks vertex).map Fin.val)) =
      (List.ofFn (fun vertex : Fin n => vertex)).flatMap
        (fun vertex => (marks vertex).map
          (fun label =>
            (vertexOffset + vertex.val,
              labelOffset + label.val))) := by
  unfold occurrences
  rw [zipIdx_ofFn]
  have hrows :
      (List.ofFn (fun vertex : Fin n =>
        ((marks vertex).map Fin.val, vertex.val))) =
      (List.ofFn (fun vertex : Fin n => vertex)).map
        (fun vertex => ((marks vertex).map Fin.val, vertex.val)) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hrows, List.flatMap_map]
  congr 1
  funext vertex
  simp [rowOccurrences, List.map_map]

/-- The left occurrences of a fielded input are the numeric occurrences of its left mark rows. -/
theorem leftOccurrences_eq_numeric
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    occurrences (0, 0)
      (List.ofFn (fun vertex =>
        (input.leftMarks vertex).map Fin.val)) =
      input.leftOccurrences := by
  simpa [FieldedInput.leftOccurrences] using
    occurrences_ofFn 0 0 input.leftMarks

/-- The right occurrences of a fielded input are the numeric occurrences of its right mark rows,
    offset past the left part. -/
theorem rightOccurrences_eq_numeric
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    occurrences
      (input.graph.val.leftVertices, P.leftFields.length)
      (List.ofFn (fun vertex =>
        (input.rightMarks vertex).map Fin.val)) =
      input.rightOccurrences := by
  simpa [FieldedInput.rightOccurrences] using
    occurrences_ofFn input.graph.val.leftVertices
      P.leftFields.length input.rightMarks

private theorem fp_entry :
    FP (Pair.prod N) Pair
      (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2 + p.2)) := by
  let context := fp_fst Pair N
  let vertex := context.comp (fp_fst N N)
  let offset := context.comp (fp_snd N N)
  let label := fp_snd Pair N
  exact vertex.pair ((offset.pair label).comp
    PlanarHom.BinaryArithmetic.fp_addition)

private theorem fp_rowOccurrences :
    FP RowInput Pair.list
      (fun p : (ℕ × ℕ) × (List ℕ × ℕ) =>
        rowOccurrences p.1 p.2) := by
  let offsets := fp_fst Pair Item
  let rowIndex := fp_snd Pair Item
  let row := rowIndex.comp (fp_fst Row N)
  let index := rowIndex.comp (fp_snd Row N)
  let vertex := ((offsets.comp (fp_fst N N)).pair index).comp
    PlanarHom.BinaryArithmetic.fp_addition
  let labelOffset := offsets.comp (fp_snd N N)
  let context := vertex.pair labelOffset
  exact ((context.pair row).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext
      Pair N Pair _ fp_entry)).congr (by intro p; rfl)

/-- A standard-TM2 program emits all source unary records from a
source-encoded nested mark table and two binary offsets. -/
theorem fp_occurrences :
    FP Input Pair.list
      (fun p : (ℕ × ℕ) × List (List ℕ) =>
        occurrences p.1 p.2) := by
  let offsets := fp_fst Pair Rows
  let rows := fp_snd Pair Rows
  let indexed := rows.comp (PlanarHom.ListIndexMachines.fp_zipIdx Row)
  let expanded := (offsets.pair indexed).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext
      Pair Item Pair.list _ fp_rowOccurrences)
  exact (expanded.comp
    (PlanarHom.ListFlattenMachines.fp_flatten Pair)).congr
      (by intro p; rfl)

end SymPlGH.TwoSorted.FieldedOccurrenceMachine
