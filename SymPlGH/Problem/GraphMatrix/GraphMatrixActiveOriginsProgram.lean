module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveVertexPrintedCode
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteIncidenceProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid active-vertex origin row

The incidence scanner produces two Boolean flags for each
declared vertex. An indexed filter retains a vertex exactly when one
of those flags is true, preserving the old numeric order. The result
is the origin list used by the compact raw graph printer.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_graphMatrixActiveOriginsProgram := natBitEncoding
abbrev GraphMatrixActiveOriginsProgram.B := boolBitEncoding
open GraphMatrixActiveOriginsProgram
abbrev GraphMatrixActiveOriginsProgram.Flags := prodBitEncoding B B
abbrev GraphMatrixActiveOriginsProgram.Indexed := prodBitEncoding N_graphMatrixActiveOriginsProgram Flags
abbrev GraphMatrixActiveOriginsProgram.L := listBitEncoding N_graphMatrixActiveOriginsProgram

/-- One numbered incidence pair is active if either endpoint column
contains its vertex. -/
noncomputable def indexedActiveFlagProgram :
    Program (ℕ × (Bool × Bool)) Bool Indexed B :=
  (ofFiniteDomain Flags B fun flags => flags.1 || flags.2).comp
    (projectSecond N_graphMatrixActiveOriginsProgram Flags)

/-- A vertex is active when one of its flags is set. -/
@[simp] theorem indexedActiveFlagProgram_run
    (index : ℕ) (flags : Bool × Bool) :
    indexedActiveFlagProgram.run (index, flags) =
      (flags.1 || flags.2) := rfl

/-- Physically enumerate the source-paid incidence row, retain active
positions and project their old numeric indices. -/
noncomputable def printedActiveOriginsProgram :
    Program Code (List ℕ) bitEncoding L :=
  (mapFramedList (projectFirst N_graphMatrixActiveOriginsProgram Flags)).comp
    ((filterFramedList indexedActiveFlagProgram).comp
      ((enumerateFramedList Flags).comp incidenceRowsProgram))

/-- The active origins program lists the active vertices. -/
@[simp] theorem printedActiveOriginsProgram_run
    (source : Code) :
    printedActiveOriginsProgram.run source =
      (((incidenceRowsProgram.run source).mapIdx
        fun index flags => (index, flags)).filter
          fun item => item.2.1 || item.2.2).map Prod.fst := by
  simp only [printedActiveOriginsProgram, Program.comp_run,
    mapFramedList_run, filterFramedList_run,
    enumerateFramedList_run]
  rfl

/-- The two incidence flags describe exactly the old edge endpoints. -/
theorem activeIncidenceFlags_iff {n : ℕ}
    (edges : List (Fin n × Fin n)) (vertex : Fin n) :
    (sourceSeen edges vertex || targetSeen edges vertex) = true ↔
      IncidentToEdge edges vertex := by
  simp only [Bool.or_eq_true, sourceSeen_eq_true_iff,
    targetSeen_eq_true_iff]
  constructor
  · rintro (⟨edge, hmem, hleft⟩ | ⟨edge, hmem, hright⟩)
    · exact ⟨edge, hmem, Or.inl hleft.symm⟩
    · exact ⟨edge, hmem, Or.inr hright.symm⟩
  · rintro ⟨edge, hmem, hleft | hright⟩
    · exact Or.inl ⟨edge, hmem, hleft.symm⟩
    · exact Or.inr ⟨edge, hmem, hright.symm⟩

/-- The costed program's output is exactly the explicit active-vertex
list, with proof terms erased to old numeric positions. -/
theorem printedActiveOriginsProgram_semantic
    (source : Code) :
    printedActiveOriginsProgram.run source =
      (printedActiveVertices (edgesOfCode source)).map Fin.val := by
  rw [printedActiveOriginsProgram_run,
    incidenceRowsProgram_semantic]
  rw [← List.ofFn_id source.val.variableCount, List.map_ofFn]
  simp only [List.mapIdx_eq_ofFn, List.length_ofFn,
    List.get_ofFn, Function.comp_apply, id_eq, Fin.cast]
  have hpair :
      List.ofFn (fun vertex : Fin source.val.variableCount =>
        (vertex.val,
          (sourceSeen (edgesOfCode source) vertex,
           targetSeen (edgesOfCode source) vertex))) =
      (List.ofFn (fun vertex : Fin source.val.variableCount =>
        vertex)).map fun vertex =>
          (vertex.val,
           (sourceSeen (edgesOfCode source) vertex,
            targetSeen (edgesOfCode source) vertex)) := by
    rw [List.map_ofFn]
    rfl
  rw [hpair]
  simp only [List.filter_map, List.map_map]
  unfold printedActiveVertices
  congr 1
  have hp : (fun vertex : Fin source.val.variableCount =>
      sourceSeen (edgesOfCode source) vertex ||
        targetSeen (edgesOfCode source) vertex) =
      (fun vertex : Fin source.val.variableCount =>
        (edgesOfCode source).any fun edge =>
          decide (vertex = edge.1 ∨ vertex = edge.2)) := by
    funext vertex
    rw [Bool.eq_iff_iff]
    simpa [List.any_eq_true, IncidentToEdge] using
      (activeIncidenceFlags_iff (edgesOfCode source) vertex)
  simp only [Function.comp_def]
  rw [hp]

end SymPlGH.Problem.GraphMatrix
