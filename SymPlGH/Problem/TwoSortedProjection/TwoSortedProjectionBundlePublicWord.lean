module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleMarkRows
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleExpansion
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficial
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateCountProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomFieldMap
public import SymPlGH.Problem.TwoSorted.TwoSortedSelectedRowProjection
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedSwap
/-!
# Public word of the marked root-order bundle

The plane proof and exact palette are erased by the official input
encoding. The word consists of the bundled graph and source-indexed
mark rows in their physical shore order.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Problem.GraphMatrix

/-- The official marked input has one selected-row field at every
private centre and no field at any old source vertex. -/
theorem gramTwoCentreRootBundleMarkedInput_publicRecord
    {l r : ℕ} (P : Presentation r l)
    (mark : Fin P.leftFields.length)
    (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) (k : ℕ) :
    (gramTwoCentreRootBundleMarkedInput P mark source hsource k).publicRecord =
      (gramTwoCentreRootBundlePlaneInput source hsource k,
        (List.replicate ((edgesOfCode source).length * 2) [mark.val],
         List.replicate source.val.variableCount [])) := by
  simp [FieldedInput.publicRecord,
    gramTwoCentreRootBundleMarkedInput,
    gramTwoCentreRootBundlePlaneInput,
    PlaneInput.swapShores, GraphCode.swapShores,
    graphCodeOfTypedLabelledEdges,
    gramTwoCentreTypedEdges]

end SymPlGH.TwoSorted
