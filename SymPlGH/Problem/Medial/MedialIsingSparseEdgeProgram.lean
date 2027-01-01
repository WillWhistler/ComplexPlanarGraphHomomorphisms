module

public import SymPlGH.Problem.Medial.MedialCrossingMultiplicityProgram
public import SymPlGH.Complexity.Structured.FramedListDedup
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# Source-paid sparse Ising edge occurrences

The normalized crossing-site row is deduplicated by pair. For each
distinct pair, the program counts its sites and prints half as many
edge occurrences. The source site's physical row length pays for
every repetition. Vertex numbers are still least-port names; a dense
vertex numbering is supplied separately.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Complexity.Structured

abbrev MedialIsingSparseEdgeProgram.N := SymPlGH.natBitEncoding
open MedialIsingSparseEdgeProgram
abbrev MedialIsingSparseEdgeProgram.L := SymPlGH.listBitEncoding N
abbrev MedialIsingSparseEdgeProgram.NN := SymPlGH.prodBitEncoding N N
abbrev MedialIsingSparseEdgeProgram.Row := SymPlGH.listBitEncoding NN
abbrev MedialIsingSparseEdgeProgram.Tables := SymPlGH.prodBitEncoding L L
abbrev MedialIsingSparseEdgeProgram.Client := SymPlGH.prodBitEncoding Row NN

/-- One occurrence per two crossings of each distinct normalized
strand pair. The names are least port numbers, not dense IDs. -/
noncomputable def sparseIsingEdgeRows
    (tables : List ℕ × List ℕ) : List (ℕ × ℕ) :=
  let rows := sortedCrossingSites tables
  ((dedupFramedList NN).run rows).flatMap fun pair =>
    List.replicate (numericCrossingMultiplicity rows pair / 2) pair

noncomputable def sparseIsingPairCopiesProgram :
    Program (List (ℕ × ℕ) × (ℕ × ℕ))
      (List (ℕ × ℕ)) Client Row := by
  let rows : Program _ _ Client Row := projectFirst Row NN
  let pair : Program _ _ Client NN := projectSecond Row NN
  let count := numericCrossingMultiplicityProgram
  let half := (projectFirst N N).comp <|
    naturalDivMod.comp
      (count.fanout (constant Client N 2))
  let bound := (framedListLengthUnary NN).comp rows
  exact (boundedReplicateValue NN).comp
    (pair.fanout (half.fanout bound))

/-- Running `sparseIsingPairCopiesProgram` on `(rows, pair)` returns `List.replicate
    (numericCrossingMultiplicity rows pair / 2) pair`. -/
@[simp] theorem sparseIsingPairCopiesProgram_run
    (rows : List (ℕ × ℕ)) (pair : ℕ × ℕ) :
    sparseIsingPairCopiesProgram.run (rows, pair) =
      List.replicate (numericCrossingMultiplicity rows pair / 2) pair := by
  have hbound : numericCrossingMultiplicity rows pair / 2 ≤
      rows.length :=
    (Nat.div_le_self _ _).trans (List.length_filter_le _ _)
  simp [sparseIsingPairCopiesProgram,
    numericCrossingMultiplicity,
    min_eq_left (show
      (rows.filter fun row => decide (row = pair)).length / 2 ≤
        rows.length from hbound)]

/-- Standard TM2 printer for the sparse Ising edge row. -/
noncomputable def sparseIsingEdgeRowsProgram :
    Program (List ℕ × List ℕ) (List (ℕ × ℕ))
      Tables Row := by
  let rows := sortedCrossingSitesProgram
  let unique := (dedupFramedList NN).comp rows
  let copies := (retainedWordRow
    sparseIsingPairCopiesProgram).comp (rows.fanout unique)
  exact (flattenFramedList NN).comp copies

/-- Running `sparseIsingEdgeRowsProgram` on `tables` returns `sparseIsingEdgeRows tables`. -/
@[simp] theorem sparseIsingEdgeRowsProgram_run
    (tables : List ℕ × List ℕ) :
    sparseIsingEdgeRowsProgram.run tables =
      sparseIsingEdgeRows tables := by
  simp [sparseIsingEdgeRowsProgram, sparseIsingEdgeRows,
    List.flatMap_def]

end SymPlGH.Medial
