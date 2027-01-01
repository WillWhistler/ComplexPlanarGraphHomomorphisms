module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentValue
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Input-paid initial labels for graph components

The graph code's vertex count is unary in its public encoding. A
standard two-tape machine emits the initial root-label row
`[0, ..., n-1]`, including one entry for each isolated vertex. This
is the first costed stage of the component extractor; propagation
along edges is separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The raw graph word yields the physically paid list of its declared
vertex indices. The program is total on malformed raw instances. -/
noncomputable def rawInitialComponentLabelsProgram :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding
      (listBitEncoding natBitEncoding) := by
  let U := unaryNatBitEncoding
  let C := RawConstraint.bitEncoding
  let L := listBitEncoding C
  let F := prodBitEncoding U L
  let fields : Program (ℕ × List RawConstraint) (List ℕ)
      F (listBitEncoding natBitEncoding) :=
    unaryRange.comp (projectFirst U L)
  refine {
    run := fun code => List.range code.variableCount
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => List.range code.variableCount)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro code
      simpa [fields, RawInstance.serialise] using
        congrArg (listBitEncoding natBitEncoding).encode
          (unaryRange_run code.variableCount)
  · apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => List.range code.variableCount)
      (raw := fields.polytime)
    · intro _; rfl
    · intro code
      simpa [fields, RawInstance.serialise] using
        congrArg (listBitEncoding natBitEncoding).encode
          (unaryRange_run code.variableCount)

/-- Proof-erased checked graph input uses the same raw TM2 machine. -/
noncomputable def initialComponentLabelsProgram :
    Program Code (List ℕ)
      bitEncoding (listBitEncoding natBitEncoding) := by
  let raw := rawInitialComponentLabelsProgram
  have hpoly : PolytimeComputable bitEncoding
      (listBitEncoding natBitEncoding)
      (fun code : Code => List.range code.val.variableCount) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun code : Code => code.val)
      (function := fun code : Code => List.range code.val.variableCount)
      (raw := raw.polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime bitEncoding
    (listBitEncoding natBitEncoding)
    (fun code : Code => List.range code.val.variableCount) hpoly

/-- The initial labels are the vertex indices. -/
@[simp] theorem initialComponentLabelsProgram_run (code : Code) :
    initialComponentLabelsProgram.run code =
      List.range code.val.variableCount := rfl

end SymPlGH.Problem.GraphMatrix
