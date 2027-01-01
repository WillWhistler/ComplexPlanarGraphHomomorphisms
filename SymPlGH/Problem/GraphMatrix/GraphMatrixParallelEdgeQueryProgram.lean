module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixFullSupportTwoStatePoint
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterQueryProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Source-paid parallel-edge graph writer

The input copy count is unary. For each source edge occurrence in order,
the writer prints that occurrence once per copy marker. The declared
vertex count is retained, so isolated vertices remain present.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixParallelEdgeQueryProgram := natBitEncoding
abbrev GraphMatrixParallelEdgeQueryProgram.U := unaryNatBitEncoding
open GraphMatrixParallelEdgeQueryProgram
abbrev GraphMatrixParallelEdgeQueryProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixParallelEdgeQueryProgram.CList := listBitEncoding C
abbrev GraphMatrixParallelEdgeQueryProgram.Fields := prodBitEncoding U CList
abbrev GraphMatrixParallelEdgeQueryProgram.RawSource := RawInstance.complexityBitEncoding
abbrev GraphMatrixParallelEdgeQueryProgram.RawInput := prodBitEncoding RawSource U

/-- Repeat each raw constraint in occurrence-major, copy-minor order. -/
def rawParallelEdgeCopies (constraints : List RawConstraint) (k : ℕ) :
    List RawConstraint :=
  constraints.flatMap fun constraint => List.replicate k constraint

/-- The physical framed-list writer for the repeated raw constraint row. -/
noncomputable def rawParallelEdgeCopiesProgram :
    Program (List RawConstraint × ℕ) (List RawConstraint)
      (prodBitEncoding CList U) CList := by
  let constraints := projectFirst CList U
  let indices := unaryRange.comp (projectSecond CList U)
  let pairs := (cartesianFramedList C N_graphMatrixParallelEdgeQueryProgram).comp
    (constraints.fanout indices)
  exact (mapFramedList (projectFirst C N_graphMatrixParallelEdgeQueryProgram)).comp pairs

/-- `rawParallelEdgeCopiesProgram` computes `rawParallelEdgeCopies`. -/
@[simp] theorem rawParallelEdgeCopiesProgram_run
    (constraints : List RawConstraint) (k : ℕ) :
    rawParallelEdgeCopiesProgram.run (constraints, k) =
      rawParallelEdgeCopies constraints k := by
  simp [rawParallelEdgeCopiesProgram, rawParallelEdgeCopies,
    List.flatMap_def, List.map_map, Function.comp_def]

/-- Physical raw output: the source's unary vertex count and the
edge-major repeated constraint row. -/
noncomputable def rawParallelEdgeFieldsProgram :
    Program (RawInstance × ℕ) (ℕ × List RawConstraint)
      RawInput Fields := by
  let source := projectFirst RawSource U
  let copies := projectSecond RawSource U
  let fields := rawIndependentSetSourceFieldsProgram.comp source
  let vertices := (projectFirst U CList).comp fields
  let constraints := (projectSecond U CList).comp fields
  let repeated := rawParallelEdgeCopiesProgram.comp
    (constraints.fanout copies)
  exact vertices.fanout repeated

/-- The fields program keeps the vertices and replaces each constraint with `k` parallel copies. -/
@[simp] theorem rawParallelEdgeFieldsProgram_run
    (source : RawInstance) (k : ℕ) :
    rawParallelEdgeFieldsProgram.run (source, k) =
      (source.variableCount, rawParallelEdgeCopies source.constraints k) := by
  simp [rawParallelEdgeFieldsProgram]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem rawParallelEdgeCopies_map {α : Type}
    (f : α → RawConstraint) (entries : List α) (k : ℕ) :
    rawParallelEdgeCopies (entries.map f) k =
      (entries.flatMap fun entry => List.replicate k entry).map f := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.map_cons, rawParallelEdgeCopies,
        List.flatMap_cons, List.map_append, List.map_replicate]
      simpa [rawParallelEdgeCopies] using ih

/-- Physical raw output equals the checked parallel-edge graph's
erased fields, for every checked source and every copy count. -/
theorem rawParallelEdgeFieldsProgram_eq_semantic
    (source : Code) (k : ℕ) :
    rawParallelEdgeFieldsProgram.run (source.val, k) =
      (fullSupportParallelEdgeCode source k).val.serialise := by
  rw [rawParallelEdgeFieldsProgram_run]
  change
    (source.val.variableCount,
      rawParallelEdgeCopies source.val.constraints k) =
    (source.val.variableCount,
      (((edgesOfCode source).flatMap fun edge =>
        List.replicate k edge).map (fun edge =>
          ({ label := 0, scope := [edge.1.val, edge.2.val] } :
            RawConstraint))))
  rw [source_constraints_eq_edge_rows]
  congr 1
  exact rawParallelEdgeCopies_map _ _ _

/-- Checked standard-TM2 writer for edge-major parallel copies. -/
noncomputable def parallelEdgeQueryProgram :
    Program (Code × ℕ) Code
      (prodBitEncoding bitEncoding U) bitEncoding := by
  have hpoly : PolytimeComputable
      (prodBitEncoding bitEncoding U) bitEncoding
      (fun input : Code × ℕ =>
        fullSupportParallelEdgeCode input.1 input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code × ℕ => (input.1.val, input.2))
      (function := fun input : Code × ℕ =>
        fullSupportParallelEdgeCode input.1 input.2)
      (raw := rawParallelEdgeFieldsProgram.polytime)
    · intro _; rfl
    · rintro ⟨source, k⟩
      change Fields.encode (rawParallelEdgeFieldsProgram.run
        (source.val, k)) =
        Fields.encode (fullSupportParallelEdgeCode source k).val.serialise
      rw [rawParallelEdgeFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- The parallel-edge program writes the graph code with each edge copied `k` times. -/
@[simp] theorem parallelEdgeQueryProgram_run
    (source : Code) (k : ℕ) :
    parallelEdgeQueryProgram.run (source, k) =
      fullSupportParallelEdgeCode source k := rfl

end SymPlGH.Problem.GraphMatrix
