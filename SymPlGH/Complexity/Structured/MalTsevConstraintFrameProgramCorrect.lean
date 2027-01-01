module

public import SymPlGH.Complexity.Structured.MalTsevConstraintFrameProgram

/-!
# Semantic correctness of the source-paid insertion router

On valid complete input rows and marker length, the outer program's
exact run equals the all-candidate frame assembly. The source-paid
program therefore inherits the assembly's frame and row-arity
theorems without silently changing its behavior on malformed input.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

private theorem mapIdx_units_eq_finRange
    {α : Type} (markers : List Unit)
    (f : ℕ → α) :
    (markers.mapIdx fun index _ => f index) =
      (List.finRange markers.length).map
        (fun index => f index.val) := by
  rw [List.mapIdx_eq_ofFn, List.ofFn_eq_map]

private theorem classClient_eq_classRows
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (coordinate : Fin n)
    (anchorRow : List (Fin d))
    (hlength : anchorRow.length = n) :
    (malTsevConstraintClassClient d indices.length
      default operation).run
        ((((markers, rows), (indices, allowed)),
          coordinate.val), anchorRow) =
      malTsevConstraintClassRows default operation
        markers rows indices allowed coordinate
          anchorRow := by
  rw [malTsevConstraintClassClient_run]
  simp only [malTsevConstraintClassRows]
  rw [malTsevRowTuple_ofFn default anchorRow hlength]

private theorem coordinateClasses_eq_classRows
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hsubset : ∀ tuple : Fin n → Fin d,
      List.ofFn tuple ∈ rows → relation tuple)
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (coordinate : Fin n) :
    (malTsevConstraintCoordinateClassesProgram d
      indices.length default operation).run
        (((markers, rows), (indices, allowed)),
          (coordinate.val, ())) =
      (malTsevConstraintAvailableRows default
        operation rows indices allowed
          coordinate).flatMap fun anchorRow =>
        malTsevConstraintClassRows default
          operation markers rows indices allowed
            coordinate anchorRow := by
  rw [malTsevConstraintCoordinateClassesProgram_run]
  dsimp only [malTsevConstraintAvailableRows]
  apply List.flatMap_congr
  intro anchorRow hrow
  obtain ⟨tuple, hsame, _, _⟩ :=
    malTsevConstraintCoordinateWitnessProgram_sound
      default operation relation hpreserves
        rows hrows hsubset indices allowed
          coordinate.val anchorRow hrow
  have hlength : anchorRow.length = n := by
    rw [hsame]
    simp
  exact classClient_eq_classRows default operation
    markers rows indices allowed coordinate
      anchorRow hlength

/-- The physical router prints exactly the semantic one-constraint
frame construction. The fixed program parameter is the length of
the physically supplied constraint index list. -/
theorem malTsevConstraintFrameProgram_eq_frameRows
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hsubset : ∀ tuple : Fin n → Fin d,
      List.ofFn tuple ∈ rows → relation tuple)
    (indices : List ℕ)
    (allowed : List (List (Fin d))) :
    (malTsevConstraintFrameProgram d indices.length
      default operation).run
        ((markers, rows), (indices, allowed)) =
      malTsevConstraintFrameRows d n default
        operation markers rows indices allowed := by
  rw [malTsevConstraintFrameProgram_run]
  simp only [malTsevConstraintFrameRows]
  congr 1
  have hmap :
      (markers.mapIdx fun coordinate marker =>
        (malTsevConstraintCoordinateClassesProgram d
          indices.length default operation).run
            (((markers, rows), (indices, allowed)),
              (coordinate, marker))) =
      (List.finRange n).map fun coordinate =>
        (malTsevConstraintCoordinateClassesProgram d
          indices.length default operation).run
            (((markers, rows), (indices, allowed)),
              (coordinate.val, ())) := by
    have hleft :
        (markers.mapIdx fun coordinate marker =>
          (malTsevConstraintCoordinateClassesProgram d
            indices.length default operation).run
              (((markers, rows), (indices, allowed)),
                (coordinate, marker))) =
        (markers.mapIdx fun coordinate _ =>
          (malTsevConstraintCoordinateClassesProgram d
            indices.length default operation).run
              (((markers, rows), (indices, allowed)),
                (coordinate, ()))) := by
      congr 1
    rw [hleft]
    have htmp :=
      mapIdx_units_eq_finRange markers
        (fun coordinate =>
          (malTsevConstraintCoordinateClassesProgram d
            indices.length default operation).run
              (((markers, rows), (indices, allowed)),
                (coordinate, ())))
    rw [hlen] at htmp
    exact htmp
  rw [hmap]
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro coordinate _
  exact coordinateClasses_eq_classRows default
    operation relation hpreserves markers rows
      hrows hsubset indices allowed coordinate

/-- The source-paid one-constraint program prints an actual frame
of the updated relation under the precise preservation hypotheses. -/
theorem malTsevConstraintFrameProgram_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (allowed : List (List (Fin d)))
    (hupdatedPreserves : SymPlGH.PreservesRelation
      operation
        (fun tuple : Fin n → Fin d =>
          relation tuple ∧
          malTsevProjectedKey default indices
            (List.ofFn tuple) ∈ allowed)) :
    MalTsevFrame
      (fun tuple : Fin n → Fin d =>
        relation tuple ∧
        malTsevProjectedKey default indices
          (List.ofFn tuple) ∈ allowed)
      (fun tuple => List.ofFn tuple ∈
        (malTsevConstraintFrameProgram d indices.length
          default operation).run
            ((markers, rows), (indices, allowed))) := by
  rw [malTsevConstraintFrameProgram_eq_frameRows
    default operation relation hpreserves markers
      hlen rows hrows hframe.subset indices allowed]
  exact malTsevConstraintFrameRows_isFrame default
    operation hmalTsev relation hpreserves
    markers hlen rows hrows hframe indices
    hindices allowed hupdatedPreserves

/-- Complete raw rows are preserved by the physical insertion
program, so its result is ready as input to another insertion. -/
theorem malTsevConstraintFrameProgram_row_length
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (indices : List ℕ)
    (allowed : List (List (Fin d)))
    (row : List (Fin d))
    (hrow : row ∈
      (malTsevConstraintFrameProgram d indices.length
        default operation).run
          ((markers, rows), (indices, allowed))) :
    row.length = n := by
  rw [malTsevConstraintFrameProgram_eq_frameRows
    default operation relation hpreserves markers
      hlen rows hrows hframe.subset indices allowed]
    at hrow
  exact malTsevConstraintFrameRows_row_length
    default operation hmalTsev relation hpreserves
      markers hlen rows hrows hframe indices
        allowed row hrow

end SymPlGH.Complexity.Structured
