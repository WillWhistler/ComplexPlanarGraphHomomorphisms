module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCanonicalScopeProgram
public import SymPlGH.Problem.Binary.BinaryMixedHolantSingletonProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid canonical mixed-Holant CSP printer

Every vertex marker in the public unary header pays for one labelled
constraint. Its edge scope comes from the checked two-pass edge scanner.
No ordering choice or proof witness is printed.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge

abbrev N_binaryMixedHolantCanonicalCSPProgram := SymPlGH.natBitEncoding
abbrev U_binaryMixedHolantCanonicalCSPProgram := SymPlGH.unaryNatBitEncoding
abbrev NN_binaryMixedHolantCanonicalCSPProgram := SymPlGH.prodBitEncoding N_binaryMixedHolantCanonicalCSPProgram N_binaryMixedHolantCanonicalCSPProgram
private abbrev Edges := SymPlGH.listBitEncoding NN_binaryMixedHolantCanonicalCSPProgram
abbrev Labels_binaryMixedHolantCanonicalCSPProgram := SymPlGH.listBitEncoding N_binaryMixedHolantCanonicalCSPProgram
abbrev BinaryMixedHolantCanonicalCSPProgram.GraphBits := SymPlGH.Medial.isingGraphNumericEncoding
open BinaryMixedHolantCanonicalCSPProgram
abbrev Context_binaryMixedHolantCanonicalCSPProgram := SymPlGH.prodBitEncoding GraphBits Labels_binaryMixedHolantCanonicalCSPProgram
abbrev ContextVertex := SymPlGH.prodBitEncoding Context_binaryMixedHolantCanonicalCSPProgram N_binaryMixedHolantCanonicalCSPProgram
abbrev C_binaryMixedHolantCanonicalCSPProgram := RawConstraint.bitEncoding
abbrev BinaryMixedHolantCanonicalCSPProgram.Constraints := SymPlGH.listBitEncoding C_binaryMixedHolantCanonicalCSPProgram

/-- Total numeric graph-and-label conversion, also defined for
malformed words. -/
def binaryMixedNumericCSPCode
    (graph : GraphCode) (labels : List ℕ) : RawInstance where
  variableCount := graph.edges.length
  constraints := (List.range graph.vertices).map fun vertex =>
    { label := labels[vertex]?.getD 0
      scope := binaryMixedNumericScope vertex graph.edges }

/-- One vertex item, with the graph/label context retained. -/
noncomputable def binaryMixedNumericConstraintProgram :
    Program ((GraphCode × List ℕ) × ℕ) RawConstraint
      ContextVertex C_binaryMixedHolantCanonicalCSPProgram := by
  let context := projectFirst Context_binaryMixedHolantCanonicalCSPProgram N_binaryMixedHolantCanonicalCSPProgram
  let vertex := projectSecond Context_binaryMixedHolantCanonicalCSPProgram N_binaryMixedHolantCanonicalCSPProgram
  let graph := (projectFirst GraphBits Labels_binaryMixedHolantCanonicalCSPProgram).comp context
  let labels := (projectSecond GraphBits Labels_binaryMixedHolantCanonicalCSPProgram).comp context
  let edges := SymPlGH.Medial.numericIsingGraphEdgesProgram.comp graph
  let scope := binaryMixedNumericScopeProgram.comp (vertex.fanout edges)
  let label := (selectFramedListGetD N_binaryMixedHolantCanonicalCSPProgram 0).comp (vertex.fanout labels)
  let fields := label.fanout scope
  refine {
    run input :=
      { label := input.1.2[input.2]?.getD 0
        scope := binaryMixedNumericScope input.2 input.1.1.edges }
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun input : (GraphCode × List ℕ) × ℕ =>
        ({ label := input.1.2[input.2]?.getD 0
           scope := binaryMixedNumericScope input.2 input.1.1.edges } : RawConstraint))
      (raw := fields.outputSize)
    · intro _; rfl
    · intro input
      change (SymPlGH.prodBitEncoding N_binaryMixedHolantCanonicalCSPProgram Labels_binaryMixedHolantCanonicalCSPProgram).encode
        (fields.run input) = C_binaryMixedHolantCanonicalCSPProgram.encode
          { label := input.1.2[input.2]?.getD 0
            scope := binaryMixedNumericScope input.2 input.1.1.edges }
      simp [fields, label, scope, graph, labels, edges]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : (GraphCode × List ℕ) × ℕ =>
        ({ label := input.1.2[input.2]?.getD 0
           scope := binaryMixedNumericScope input.2 input.1.1.edges } : RawConstraint))
      (raw := fields.polytime)
    · intro _; rfl
    · intro input
      change (SymPlGH.prodBitEncoding N_binaryMixedHolantCanonicalCSPProgram Labels_binaryMixedHolantCanonicalCSPProgram).encode
        (fields.run input) = C_binaryMixedHolantCanonicalCSPProgram.encode
          { label := input.1.2[input.2]?.getD 0
            scope := binaryMixedNumericScope input.2 input.1.1.edges }
      simp [fields, label, scope, graph, labels, edges]
      rfl

@[simp] theorem binaryMixedNumericConstraintProgram_run
    (graph : GraphCode) (labels : List ℕ) (vertex : ℕ) :
    binaryMixedNumericConstraintProgram.run ((graph, labels), vertex) =
      { label := labels[vertex]?.getD 0
        scope := binaryMixedNumericScope vertex graph.edges } := rfl

/-- Full standard-TM2 numeric graph-to-CSP writer. The graph header
pays for isolates; the framed edge list pays for every scope scan. -/
noncomputable def binaryMixedNumericCSPCodeProgram :
    Program (GraphCode × List ℕ) RawInstance Context_binaryMixedHolantCanonicalCSPProgram
      RawInstance.complexityBitEncoding := by
  let graph := projectFirst GraphBits Labels_binaryMixedHolantCanonicalCSPProgram
  let edges := SymPlGH.Medial.numericIsingGraphEdgesProgram.comp graph
  let count := SymPlGH.Medial.numericIsingGraphVertexCountProgram.comp graph
  let vertices := unaryRange.comp count
  let constraints : Program (GraphCode × List ℕ) (List RawConstraint)
      Context_binaryMixedHolantCanonicalCSPProgram Constraints :=
    (retainedWordRow binaryMixedNumericConstraintProgram).comp
      ((Program.identity Context_binaryMixedHolantCanonicalCSPProgram).fanout vertices)
  let fields := ((framedListLengthUnary NN_binaryMixedHolantCanonicalCSPProgram).comp edges).fanout constraints
  refine {
    run input := binaryMixedNumericCSPCode input.1 input.2
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun input : GraphCode × List ℕ =>
        binaryMixedNumericCSPCode input.1 input.2)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro input
      change (SymPlGH.prodBitEncoding U_binaryMixedHolantCanonicalCSPProgram Constraints).encode
        (fields.run input) =
          RawInstance.complexityBitEncoding.encode
            (binaryMixedNumericCSPCode input.1 input.2)
      simp [fields, constraints, vertices,
        binaryMixedNumericCSPCode]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : GraphCode × List ℕ =>
        binaryMixedNumericCSPCode input.1 input.2)
      (raw := fields.polytime)
    · intro _; rfl
    · intro input
      change (SymPlGH.prodBitEncoding U_binaryMixedHolantCanonicalCSPProgram Constraints).encode
        (fields.run input) =
          RawInstance.complexityBitEncoding.encode
            (binaryMixedNumericCSPCode input.1 input.2)
      simp [fields, constraints, vertices,
        binaryMixedNumericCSPCode]
      rfl

/-- Running `binaryMixedNumericCSPCodeProgram` on `(graph, labels)` returns
    `binaryMixedNumericCSPCode graph labels`. -/
@[simp] theorem binaryMixedNumericCSPCodeProgram_run
    (graph : GraphCode) (labels : List ℕ) :
    binaryMixedNumericCSPCodeProgram.run (graph, labels) =
      binaryMixedNumericCSPCode graph labels := rfl

/-- On a validated source, the paid numeric writer returns precisely
the earlier checked canonical CSP instance. -/
theorem binaryMixedNumericCSPCode_eq_canonical
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) :
    binaryMixedNumericCSPCode input.val.1.val input.val.2 =
      binaryMixedCanonicalCSPCode E roster input := by
  unfold binaryMixedNumericCSPCode binaryMixedCanonicalCSPCode
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.ofFn_eq_map]
  rw [List.map_map]
  apply List.map_congr_left
  intro vertex _
  simp only [Function.comp_apply, binaryMixedHolantLabel]
  rw [binaryMixedNumericScope_eq_typed]

end SymPlGH.GHStatement
