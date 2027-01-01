module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentFiberOriginsProgram
public import SymPlGH.Problem.CSPFirstScopeProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Costed compact ranks of one raw graph-edge occurrence

The physical component-origin list supplies the local index of each
endpoint by a first-occurrence scan. A missing endpoint receives the
list length, matching `List.idxOf` and permitting a total raw client.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev originsEncoding := listBitEncoding natBitEncoding
abbrev edgeInputEncoding :=
  prodBitEncoding originsEncoding RawConstraint.bitEncoding

noncomputable def rawEdgeEndpointProgram (position : ℕ) :
    Program (List ℕ × RawConstraint) ℕ
      edgeInputEncoding natBitEncoding := by
  let O := originsEncoding
  let C := RawConstraint.bitEncoding
  let I := edgeInputEncoding
  let scope := RawConstraint.scopeProgram.comp (projectSecond O C)
  let index := constant I natBitEncoding position
  exact (selectFramedListGetD natBitEncoding 0).comp
    (index.fanout scope)

@[simp] theorem rawEdgeEndpointProgram_run
    (position : ℕ) (origins : List ℕ) (edge : RawConstraint) :
    (rawEdgeEndpointProgram position).run (origins, edge) =
      edge.scope[position]?.getD 0 := by
  simp [rawEdgeEndpointProgram]

/-- Two local endpoint ranks, with absent endpoints mapped to the
origin-list length. Both first-index scans are source-paid. -/
noncomputable def rawEdgeRanksProgram :
    Program (List ℕ × RawConstraint) (ℕ × ℕ)
      edgeInputEncoding
      (prodBitEncoding natBitEncoding natBitEncoding) := by
  let origins := projectFirst originsEncoding RawConstraint.bitEncoding
  let first := (firstIndexFramedList natBitEncoding).comp
    ((rawEdgeEndpointProgram 0).fanout origins)
  let second := (firstIndexFramedList natBitEncoding).comp
    ((rawEdgeEndpointProgram 1).fanout origins)
  exact first.fanout second

/-- The edge ranks program computes the ranks of the edge endpoints. -/
@[simp] theorem rawEdgeRanksProgram_run
    (origins : List ℕ) (edge : RawConstraint) :
    rawEdgeRanksProgram.run (origins, edge) =
      (origins.idxOf (edge.scope[0]?.getD 0),
        origins.idxOf (edge.scope[1]?.getD 0)) := by
  simp [rawEdgeRanksProgram]

end SymPlGH.Problem.GraphMatrix
