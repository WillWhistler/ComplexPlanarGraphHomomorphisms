module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentInitialLabels
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Costed source and target incidence flags

The printed source and target endpoint columns are searched by a
physical first-index scan. A retained-row host runs both searches
for every declared vertex marker. The complete Boolean row is
computed in standard polynomial TM2 time from the public graph code.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixDirectedBipartiteIncidenceProgram.N := natBitEncoding
open GraphMatrixDirectedBipartiteIncidenceProgram
abbrev GraphMatrixDirectedBipartiteIncidenceProgram.L := listBitEncoding N
abbrev GraphMatrixDirectedBipartiteIncidenceProgram.Columns := prodBitEncoding L L
abbrev GraphMatrixDirectedBipartiteIncidenceProgram.Input := prodBitEncoding Columns N
abbrev GraphMatrixDirectedBipartiteIncidenceProgram.Flags := prodBitEncoding boolBitEncoding boolBitEncoding

/-- A source-paid framed-list membership test. -/
noncomputable def naturalRowContains :
    Program (ℕ × List ℕ) Bool
      (prodBitEncoding N L) boolBitEncoding := by
  let target : Program (ℕ × List ℕ) ℕ
      (prodBitEncoding N L) N := projectFirst N L
  let row : Program (ℕ × List ℕ) (List ℕ)
      (prodBitEncoding N L) L := projectSecond N L
  let index := firstIndexFramedList N
  let length := (lengthFramedList N).comp row
  exact lessThan.comp (index.fanout length)

/-- `naturalRowContains` decides membership in the row. -/
@[simp] theorem naturalRowContains_run
    (target : ℕ) (row : List ℕ) :
    naturalRowContains.run (target, row) =
      decide (target ∈ row) := by
  simp [naturalRowContains, List.idxOf_lt_length_iff]

/-- Test one numeric vertex against both endpoint columns. -/
noncomputable def incidenceAtProgram :
    Program ((List ℕ × List ℕ) × ℕ) (Bool × Bool)
      Input Flags := by
  let columns : Program ((List ℕ × List ℕ) × ℕ)
      (List ℕ × List ℕ) Input Columns :=
    projectFirst Columns N
  let vertex : Program ((List ℕ × List ℕ) × ℕ)
      ℕ Input N := projectSecond Columns N
  let source := (projectFirst L L).comp columns
  let target := (projectSecond L L).comp columns
  let sourceFlag := naturalRowContains.comp
    (vertex.fanout source)
  let targetFlag := naturalRowContains.comp
    (vertex.fanout target)
  exact sourceFlag.fanout targetFlag

/-- The incidence program decides whether the vertex is a source and whether it is a target. -/
@[simp] theorem incidenceAtProgram_run
    (source target : List ℕ) (vertex : ℕ) :
    incidenceAtProgram.run ((source, target), vertex) =
      (decide (vertex ∈ source),
       decide (vertex ∈ target)) := by
  simp [incidenceAtProgram]

/-- The two physical endpoint columns, retaining their occurrence
order and all repeated edges. -/
noncomputable def endpointColumnsProgram :
    Program Code (List ℕ × List ℕ)
      bitEncoding Columns :=
  (endpointRowProgram 0).fanout (endpointRowProgram 1)

/-- The endpoint columns program lists the sources and targets of the edges. -/
@[simp] theorem endpointColumnsProgram_run
    (code : Code) :
    endpointColumnsProgram.run code =
      ((edgesOfCode code).map fun edge => edge.1.val,
       (edgesOfCode code).map fun edge => edge.2.val) := by
  change ((endpointRowProgram 0).run code,
    (endpointRowProgram 1).run code) = _
  rw [endpointRowProgram_source,
    endpointRowProgram_target]

/-- A vertex is in the source column exactly when it is a source vertex. -/
theorem sourceColumn_mem_iff (code : Code)
    (vertex : Fin code.val.variableCount) :
    vertex.val ∈
        ((edgesOfCode code).map fun edge => edge.1.val) ↔
      SourceVertex (edgesOfCode code) vertex := by
  constructor
  · intro h
    obtain ⟨edge, hmem, heq⟩ := List.mem_map.mp h
    exact ⟨edge, hmem, Fin.ext heq⟩
  · rintro ⟨edge, hmem, heq⟩
    exact List.mem_map.mpr
      ⟨edge, hmem, congrArg Fin.val heq⟩

/-- A vertex is in the target column exactly when it is a target vertex. -/
theorem targetColumn_mem_iff (code : Code)
    (vertex : Fin code.val.variableCount) :
    vertex.val ∈
        ((edgesOfCode code).map fun edge => edge.2.val) ↔
      TargetVertex (edgesOfCode code) vertex := by
  constructor
  · intro h
    obtain ⟨edge, hmem, heq⟩ := List.mem_map.mp h
    exact ⟨edge, hmem, Fin.ext heq⟩
  · rintro ⟨edge, hmem, heq⟩
    exact List.mem_map.mpr
      ⟨edge, hmem, congrArg Fin.val heq⟩

/-- Each costed pair of numeric flags agrees with the semantic
source and target incidence of the corresponding finite vertex. -/
theorem incidenceAtProgram_code
    (code : Code) (vertex : Fin code.val.variableCount) :
    incidenceAtProgram.run
        (endpointColumnsProgram.run code, vertex.val) =
      (sourceSeen (edgesOfCode code) vertex,
       targetSeen (edgesOfCode code) vertex) := by
  rw [endpointColumnsProgram_run, incidenceAtProgram_run]
  have hsource :
      decide (vertex.val ∈
          ((edgesOfCode code).map fun edge => edge.1.val)) =
        sourceSeen (edgesOfCode code) vertex := by
    by_cases h : SourceVertex (edgesOfCode code) vertex
    · have hs := (sourceSeen_eq_true_iff _ _).mpr h
      simp [sourceColumn_mem_iff, h, hs]
    · have hs : sourceSeen (edgesOfCode code) vertex = false := by
        cases hs : sourceSeen (edgesOfCode code) vertex with
        | false => rfl
        | true => exact (h ((sourceSeen_eq_true_iff _ _).mp hs)).elim
      simp [sourceColumn_mem_iff, h, hs]
  have htarget :
      decide (vertex.val ∈
          ((edgesOfCode code).map fun edge => edge.2.val)) =
        targetSeen (edgesOfCode code) vertex := by
    by_cases h : TargetVertex (edgesOfCode code) vertex
    · have ht := (targetSeen_eq_true_iff _ _).mpr h
      simp [targetColumn_mem_iff, h, ht]
    · have ht : targetSeen (edgesOfCode code) vertex = false := by
        cases ht : targetSeen (edgesOfCode code) vertex with
        | false => rfl
        | true => exact (h ((targetSeen_eq_true_iff _ _).mp ht)).elim
      simp [targetColumn_mem_iff, h, ht]
  exact Prod.ext hsource htarget

/-- Run the two membership scans once per declared vertex. The
retained-column host keeps the printed columns available across the
whole source-paid vertex row. -/
noncomputable def incidenceRowsProgram :
    Program Code (List (Bool × Bool))
      bitEncoding (listBitEncoding Flags) :=
  (retainedWordRow incidenceAtProgram).comp
    (endpointColumnsProgram.fanout initialComponentLabelsProgram)

/-- The incidence rows program records for each vertex whether it is a source and whether it is a
    target. -/
@[simp] theorem incidenceRowsProgram_run
    (code : Code) :
    incidenceRowsProgram.run code =
      (List.range code.val.variableCount).map fun vertex =>
        (decide (vertex ∈
          ((edgesOfCode code).map fun edge => edge.1.val)),
         decide (vertex ∈
          ((edgesOfCode code).map fun edge => edge.2.val))) := by
  simp [incidenceRowsProgram]

/-- The physical numeric range is the semantic finite-vertex range,
including isolated vertices. -/
theorem incidenceRowsProgram_semantic
    (code : Code) :
    incidenceRowsProgram.run code =
      (List.finRange code.val.variableCount).map fun vertex =>
        (sourceSeen (edgesOfCode code) vertex,
         targetSeen (edgesOfCode code) vertex) := by
  rw [incidenceRowsProgram_run,
    ← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro vertex _
  simpa only [Function.comp_apply, incidenceAtProgram_run,
    endpointColumnsProgram_run] using
    incidenceAtProgram_code code vertex

end SymPlGH.Problem.GraphMatrix
