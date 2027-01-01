module

public import SymPlGH.Problem.MonomialPhase
public import SymPlGH.Problem.MonomialMatrix
public import PlanarHom.Structures
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import SymPlGH.Problem.Two.TwoSorted

/-!
# Ordered two-centre query code

One source edge occurrence receives two private right-shore vertices
and four ordered edges. The Boolean label records which of `B` and
`conj(B)` is used at that occurrence. The code keeps source isolates
and repeated edge occurrences.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.Problem.GraphMatrix

/-- Forget the labels of a typed two-table edge list. -/
def graphCodeOfTypedLabelledEdges {n m : ℕ}
    (edges : List ((Fin n × Fin m) × Bool)) : GraphCode where
  leftVertices := n
  rightVertices := m
  edges := edges.map fun edge => (edge.1.1.val, edge.1.2.val)

/-- The graph code of a list of typed labelled edges is valid. -/
theorem graphCodeOfTypedLabelledEdges_valid {n m : ℕ}
    (edges : List ((Fin n × Fin m) × Bool)) :
    (graphCodeOfTypedLabelledEdges edges).Valid := by
  intro e
  have hmem := List.get_mem
    (graphCodeOfTypedLabelledEdges edges).edges e
  obtain ⟨edge, _, heq⟩ := List.mem_map.mp hmem
  change ((graphCodeOfTypedLabelledEdges edges).edges.get e).1 < n ∧
    ((graphCodeOfTypedLabelledEdges edges).edges.get e).2 < m
  rw [← heq]
  exact ⟨edge.1.1.isLt, edge.1.2.isLt⟩

/-- The slots 1 and 3 meet the second old endpoint. -/
def gramSlotSecondEndpoint (slot : Fin 4) : Bool :=
  decide (slot = 1 ∨ slot = 3)

/-- The slots 2 and 3 meet the second private centre. -/
def gramSlotSecondCentre (slot : Fin 4) : Bool :=
  decide (slot = 2 ∨ slot = 3)

/-- The slots 1 and 2 use the conjugate binary table. -/
def gramSlotConjugate (slot : Fin 4) : Bool :=
  decide (slot = 1 ∨ slot = 2)

/-- The typed four-edge row attached to an ordered source occurrence. -/
def gramTwoCentreTypedEdges (source : Code) :
    List ((Fin source.val.variableCount ×
      Fin ((edgesOfCode source).length * 2)) × Bool) :=
  List.ofFn fun slot : Fin ((edgesOfCode source).length * 4) =>
    let pair := finProdFinEquiv.symm slot
    let ends := (edgesOfCode source)[pair.1]
    ((if gramSlotSecondEndpoint pair.2 then ends.2 else ends.1,
      finProdFinEquiv
        (pair.1, if gramSlotSecondCentre pair.2 then 1 else 0)),
     gramSlotConjugate pair.2)

/-- The two-centre Gram gadget has four typed edges per source edge. -/
@[simp] theorem gramTwoCentreTypedEdges_length (source : Code) :
    (gramTwoCentreTypedEdges source).length =
      (edgesOfCode source).length * 4 := by
  simp [gramTwoCentreTypedEdges]

/-- The graph query underlying the labelled two-centre construction. -/
def gramTwoCentreGraphCode (source : Code) : GraphCode :=
  graphCodeOfTypedLabelledEdges (gramTwoCentreTypedEdges source)

/-- The two-centre Gram graph code is valid. -/
theorem gramTwoCentreGraphCode_valid (source : Code) :
    (gramTwoCentreGraphCode source).Valid :=
  graphCodeOfTypedLabelledEdges_valid _

/-- The two-centre Gram graph has one left vertex per variable. -/
@[simp] theorem gramTwoCentreGraphCode_leftVertices (source : Code) :
    (gramTwoCentreGraphCode source).leftVertices =
      source.val.variableCount := rfl

/-- The two-centre Gram graph has two right vertices per edge. -/
@[simp] theorem gramTwoCentreGraphCode_rightVertices (source : Code) :
    (gramTwoCentreGraphCode source).rightVertices =
      (edgesOfCode source).length * 2 := rfl

/-- The two-centre Gram graph code has four edges per source edge. -/
@[simp] theorem gramTwoCentreGraphCode_edges_length (source : Code) :
    (gramTwoCentreGraphCode source).edges.length =
      (edgesOfCode source).length * 4 := by
  simp [gramTwoCentreGraphCode, graphCodeOfTypedLabelledEdges,
    gramTwoCentreTypedEdges]

end SymPlGH.TwoSorted
