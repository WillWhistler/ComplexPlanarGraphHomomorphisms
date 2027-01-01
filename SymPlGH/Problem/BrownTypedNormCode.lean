module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetPlane

/-!
# Typed two-centre code for a product of row norm kernels

The two private right-shore centres receive labels by centre: both
edges at the first use the first table, and both at the second use
the second table. Forgetting labels gives exactly the established
two-centre plane graph, including loops, parallel edges and isolates.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.Problem.GraphMatrix

/-- Four edge occurrences per source edge, labelled by centre. -/
def normTwoCentreTypedEdges (source : Code) :
    List ((Fin source.val.variableCount ×
      Fin ((edgesOfCode source).length * 2)) × Bool) :=
  List.ofFn fun slot : Fin ((edgesOfCode source).length * 4) =>
    let pair := finProdFinEquiv.symm slot
    let ends := (edgesOfCode source)[pair.1]
    ((if gramSlotSecondEndpoint pair.2 then ends.2 else ends.1,
      finProdFinEquiv
        (pair.1, if gramSlotSecondCentre pair.2 then 1 else 0)),
     gramSlotSecondCentre pair.2)

/-- The norm two centre typed edges are four times as many as the edges of the code. -/
@[simp] theorem normTwoCentreTypedEdges_length (source : Code) :
    (normTwoCentreTypedEdges source).length =
      (edgesOfCode source).length * 4 := by
  simp [normTwoCentreTypedEdges]

/-- The typed two-centre graph code of a source. -/
def normTwoCentreGraphCode (source : Code) : GraphCode :=
  graphCodeOfTypedLabelledEdges (normTwoCentreTypedEdges source)

/-- The two-centre norm code has the source variables as left vertices. -/
@[simp] theorem normTwoCentreGraphCode_leftVertices (source : Code) :
    (normTwoCentreGraphCode source).leftVertices =
      source.val.variableCount := rfl

/-- The two-centre norm code has two right vertices per source edge. -/
@[simp] theorem normTwoCentreGraphCode_rightVertices (source : Code) :
    (normTwoCentreGraphCode source).rightVertices =
      (edgesOfCode source).length * 2 := rfl

/-- The two-centre norm code is the Gram two-centre code. -/
theorem normTwoCentreGraphCode_eq_gram (source : Code) :
    normTwoCentreGraphCode source =
      gramTwoCentreGraphCode source := by
  unfold normTwoCentreGraphCode gramTwoCentreGraphCode graphCodeOfTypedLabelledEdges
    normTwoCentreTypedEdges gramTwoCentreTypedEdges
  congr 1
  simp only [List.map_ofFn]
  congr 1

/-- The two-centre norm code has four edges per source edge. -/
@[simp] theorem normTwoCentreGraphCode_edges_length (source : Code) :
    (normTwoCentreGraphCode source).edges.length =
      (edgesOfCode source).length * 4 := by
  rw [normTwoCentreGraphCode_eq_gram]
  exact gramTwoCentreGraphCode_edges_length source

end SymPlGH.TwoSorted
