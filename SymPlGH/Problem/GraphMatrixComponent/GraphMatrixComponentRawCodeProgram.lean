module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentEdgePrintProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Costed raw component graph word from one origin list

The physical origin list pays for the unary count in the emitted
binary-CSP graph code. The checked-code lift and outer root list are
separate stages.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev GraphMatrixComponentRawCodeProgram.O := listBitEncoding natBitEncoding
open GraphMatrixComponentRawCodeProgram
abbrev GraphMatrixComponentRawCodeProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixComponentRawCodeProgram.E := listBitEncoding C
abbrev GraphMatrixComponentRawCodeProgram.I := prodBitEncoding O E

/-- Total raw component-code assembler. Invalid input endpoints are
discarded by the edge printer; the vertex count is the actual number
of origin frames. -/
def rawCompactCode (origins : List ℕ)
    (edges : List RawConstraint) : RawInstance :=
  { variableCount := origins.length
    constraints := (edges.map (rawCompactEdge origins)).flatten }

/-- The standard TM2 raw-code assembler. Its output serializer is
exactly the unary-count/framed-constraint field pair. -/
noncomputable def rawCompactCodeProgram :
    Program (List ℕ × List RawConstraint) RawInstance
      I RawInstance.complexityBitEncoding := by
  let origins : Program (List ℕ × List RawConstraint)
      (List ℕ) I O := projectFirst O E
  let count := (framedListLengthUnary natBitEncoding).comp origins
  let compact := rawCompactEdgesProgram
  let fields := count.fanout compact
  refine {
    run := fun input => rawCompactCode input.1 input.2
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun input : List ℕ × List RawConstraint =>
        rawCompactCode input.1 input.2)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro input
      change (prodBitEncoding unaryNatBitEncoding E).encode
          (fields.run input) =
        RawInstance.complexityBitEncoding.encode
          (rawCompactCode input.1 input.2)
      simp [fields, count, compact, origins, rawCompactCode]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : List ℕ × List RawConstraint =>
        rawCompactCode input.1 input.2)
      (raw := fields.polytime)
    · intro _; rfl
    · intro input
      change (prodBitEncoding unaryNatBitEncoding E).encode
          (fields.run input) =
        RawInstance.complexityBitEncoding.encode
          (rawCompactCode input.1 input.2)
      simp [fields, count, compact, origins, rawCompactCode]
      rfl

/-- `rawCompactCodeProgram` computes `rawCompactCode`. -/
@[simp] theorem rawCompactCodeProgram_run
    (origins : List ℕ) (edges : List RawConstraint) :
    rawCompactCodeProgram.run (origins, edges) =
      rawCompactCode origins edges := rfl

/-- An edge printed by the total raw client is a valid binary graph
constraint on the printed origin count. -/
private theorem rawCompactEdge_wellFormed
    (origins : List ℕ) (edge item : RawConstraint)
    (hitem : item ∈ rawCompactEdge origins edge) :
    item.WellFormed binaryFamily origins.length := by
  let first := origins.idxOf (edge.scope[0]?.getD 0)
  let second := origins.idxOf (edge.scope[1]?.getD 0)
  by_cases hvalid : first < origins.length ∧
      second < origins.length
  · have hitem' : item =
        ({ label := 0, scope := [first, second] } : RawConstraint) := by
      simpa [rawCompactEdge, first, second, hvalid] using hitem
    subst item
    refine ⟨by simp [binaryFamily], by simp [binaryFamily], ?_⟩
    intro value hvalue
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvalue
    rcases hvalue with hfirst | hsecond
    · subst value; exact hvalid.1
    · subst value; exact hvalid.2
  · have hnone : rawCompactEdge origins edge = [] := by
      simp [rawCompactEdge, first, second, hvalid]
    simp [hnone] at hitem

/-- The raw component printer always emits a validated public binary
graph code, even on malformed origin and edge words. -/
theorem rawCompactCode_wellFormed
    (origins : List ℕ) (edges : List RawConstraint) :
    (rawCompactCode origins edges).WellFormed binaryFamily := by
  constructor
  intro item hitem
  change item ∈ (edges.map (rawCompactEdge origins)).flatten at hitem
  obtain ⟨printed, hprinted, hmem⟩ := List.mem_flatten.mp hitem
  obtain ⟨edge, _hedge, rfl⟩ := List.mem_map.mp hprinted
  exact rawCompactEdge_wellFormed origins edge item hmem

/-- The checked public graph code assembled from any origin row. -/
def compactCheckedCode (origins : List ℕ)
    (edges : List RawConstraint) : Code :=
  ⟨rawCompactCode origins edges,
    rawCompactCode_wellFormed origins edges⟩

/-- A nonempty origin row prints a positive public graph code. -/
def compactPositiveCode (origins : List ℕ)
    (edges : List RawConstraint)
    (hpositive : 0 < origins.length) : PositiveCode :=
  ⟨compactCheckedCode origins edges, hpositive⟩

end SymPlGH.Problem.GraphMatrix
