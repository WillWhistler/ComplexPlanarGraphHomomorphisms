module

public import SymPlGH.Problem.Planar.PlanarThreeColouringFusedAnchorGraphWriter
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHardness
public import SymPlGH.Complexity.EncodingTransport

/-!
# Costed reduction to unrestricted numbered graph three-colourings

The source-paid writer produces exactly the public graph word. The
representation transport below therefore reuses its same standard-TM2
machine to produce a typed numbered graph. The sixfold colour-frame
count is removed by the separately proved exact recovery program.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

/-- The exact graph-word writer as a typed polynomial-time graph
transformation. The input and output encodings are the two official
public problem encodings. -/
noncomputable def positiveOneInThreeToFusedAnchorGraph :
    Program PositiveOneInThreeCNF NumberedThreeColouringGraph
      PositiveOneInThreeHardness.targetEncoding
      numberedThreeColouringBitEncoding := by
  let graph := fusedAnchorNumberedGraph
  have houtput (formula : PositiveOneInThreeCNF) :
      alphabetWordBitEncoding.encode
          (FusedAnchorGraphWriter.typedGraphWord.run formula) =
        numberedThreeColouringBitEncoding.encode (graph formula) := by
    rw [FusedAnchorGraphWriter.typedGraphWord_run]
    rfl
  exact {
    run := graph
    outputSize := PolynomialOutputSize.transport_encoding
      id graph (fun _ => rfl) houtput
        FusedAnchorGraphWriter.typedGraphWord.outputSize
    polytime := PolytimeComputable.transport_encoding
      id graph (fun _ => rfl) houtput
        FusedAnchorGraphWriter.typedGraphWord.polytime }

/-- The reduction program computes the fused anchor numbered graph. -/
@[simp] theorem positiveOneInThreeToFusedAnchorGraph_run
    (formula : PositiveOneInThreeCNF) :
    positiveOneInThreeToFusedAnchorGraph.run formula =
      fusedAnchorNumberedGraph formula := rfl

end SymPlGH.Problem
