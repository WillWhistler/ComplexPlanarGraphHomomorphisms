module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeCutSource
public import SymPlGH.Bridge.Numeric.NumericUndirectedComponentRootProgram
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRootListProgram
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid component roots of the product-type parity graph

The physical parity-edge list already contains in-range endpoint IDs.
Discarding its equality/disequality bit gives the underlying undirected
multigraph. A bounded reachability scan prints the least numbered root
for every declared source variable, including isolates. Fixed points
of that root row are the component roots.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

abbrev N_booleanCSPProductTypeComponentRootsProgram := natBitEncoding
abbrev B_booleanCSPProductTypeComponentRootsProgram := boolBitEncoding
abbrev BooleanCSPProductTypeComponentRootsProgram.PairBits := prodBitEncoding N_booleanCSPProductTypeComponentRootsProgram N_booleanCSPProductTypeComponentRootsProgram
open BooleanCSPProductTypeComponentRootsProgram
abbrev BooleanCSPProductTypeComponentRootsProgram.EdgeBits := prodBitEncoding N_booleanCSPProductTypeComponentRootsProgram (prodBitEncoding N_booleanCSPProductTypeComponentRootsProgram B_booleanCSPProductTypeComponentRootsProgram)
abbrev BooleanCSPProductTypeComponentRootsProgram.PairListBits := listBitEncoding PairBits
abbrev NatListBits := listBitEncoding N_booleanCSPProductTypeComponentRootsProgram

/-- Erase the parity target while retaining both ordered physical
endpoint numbers. -/
noncomputable def productTypeEraseParityBitProgram :
    Program (ℕ × (ℕ × Bool)) (ℕ × ℕ)
      EdgeBits PairBits := by
  let left := projectFirst N_booleanCSPProductTypeComponentRootsProgram (prodBitEncoding N_booleanCSPProductTypeComponentRootsProgram B_booleanCSPProductTypeComponentRootsProgram)
  let tail := projectSecond N_booleanCSPProductTypeComponentRootsProgram (prodBitEncoding N_booleanCSPProductTypeComponentRootsProgram B_booleanCSPProductTypeComponentRootsProgram)
  let right := (projectFirst N_booleanCSPProductTypeComponentRootsProgram B_booleanCSPProductTypeComponentRootsProgram).comp tail
  exact left.fanout right

/-- The erase program drops the parity bit of an edge. -/
@[simp] theorem productTypeEraseParityBitProgram_run
    (left right : ℕ) (unequal : Bool) :
    productTypeEraseParityBitProgram.run
      (left, (right, unequal)) = (left, right) := rfl

/-- Print the physical undirected endpoint list in the same edge
order used by the Boolean parity solver. -/
noncomputable def fixedProductTypeEndpointPairsProgram :
    Program RawInstance (List (ℕ × ℕ))
      RawInstance.complexityBitEncoding PairListBits :=
  (mapFramedList productTypeEraseParityBitProgram).comp
    (fixedProductTypeAllEdgesProgram P language data)

/-- The endpoint pairs program lists the endpoint pairs of the product-type constraints. -/
@[simp] theorem fixedProductTypeEndpointPairsProgram_run
    (code : RawInstance) :
    (fixedProductTypeEndpointPairsProgram P language data).run code =
      ((fixedProductTypeAllEdgesProgram P language data).run code).map
        fun edge => (edge.1, edge.2.1) := rfl

/-- The source-declared vertex range is paid for by the physical
unary variable-count field. -/
noncomputable def productTypeVertexRangeProgram :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding NatListBits :=
  unaryRange.comp RawInstance.variableCountUnaryProgram

@[simp] theorem productTypeVertexRangeProgram_run
    (code : RawInstance) :
    productTypeVertexRangeProgram.run code =
      List.range code.variableCount := by
  simp [productTypeVertexRangeProgram]

/-- Print one least component root per declared variable. The
underlying bounded reachability machine is source-paid. -/
noncomputable def fixedProductTypeAllComponentRootsProgram :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding NatListBits :=
  (retainedWordRow numericUndirectedComponentRootProgram).comp
    (((fixedProductTypeEndpointPairsProgram P language data).fanout
      productTypeVertexRangeProgram).fanout
        productTypeVertexRangeProgram)

/-- The component roots program computes the root of each variable's component. -/
@[simp] theorem fixedProductTypeAllComponentRootsProgram_run
    (code : RawInstance) :
    (fixedProductTypeAllComponentRootsProgram
      P language data).run code =
      (List.range code.variableCount).map fun start =>
        numericUndirectedComponentRootProgram.run
          (((fixedProductTypeEndpointPairsProgram
            P language data).run code,
            List.range code.variableCount), start) := by
  simp [fixedProductTypeAllComponentRootsProgram]

/-- Select precisely the self-root positions of the complete root
row. The output is a framed list, so each component is paid by a
physical source vertex frame. -/
noncomputable def fixedProductTypeRootIndicesProgram :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding NatListBits :=
  SymPlGH.Problem.GraphMatrix.fixedRootIndicesProgram.comp
    (fixedProductTypeAllComponentRootsProgram P language data)

/-- The root indices program lists the distinct component roots. -/
@[simp] theorem fixedProductTypeRootIndicesProgram_run
    (code : RawInstance) :
    (fixedProductTypeRootIndicesProgram P language data).run code =
      SymPlGH.Problem.GraphMatrix.fixedRootIndices
        ((fixedProductTypeAllComponentRootsProgram
          P language data).run code) := by
  simp [fixedProductTypeRootIndicesProgram]

end SymPlGH.Bridge
