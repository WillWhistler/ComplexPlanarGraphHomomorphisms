module

public import SymPlGH.Problem.Fielded.FieldedComponentNumbering
public import SymPlGH.Statement.PlaneGraphConnectivityTransport

/-!
# Restore the literal numbered graph in each printed component

The printed endpoint lookups are the inverse of the selected
site numberings. Each occurrence retains its original edge and
its two shore addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PlaneInput

open PlanarCounting.Statement (MultiGraph)

variable (input : PlaneInput) (i : Fin input.completionComponentParts.length)

abbrev FieldedFieldedComponentGraph.selected := input.completionComponentSelection i
open FieldedFieldedComponentGraph
abbrev FieldedFieldedComponentGraph.left := input.componentLeftAddresses i
abbrev FieldedFieldedComponentGraph.right := input.componentRightAddresses i
abbrev FieldedFieldedComponentGraph.original := input.val.toGraph (Classical.choose input.property)

/-- The literal numbered graph produced by the component writer. -/
def numberedComponentCode : GraphCode :=
  ⟨(left input i).length,(right input i).length,
    fieldedComponentEdgeRows (left input i) (right input i) input.val.edges⟩

private theorem numberedEdges_eq (input : PlaneInput) (i : Fin input.completionComponentParts.length) :
    (input.numberedComponentCode i).edges =
      (input.componentEdgeAddresses i).map (fun e =>
        let ends := input.val.edges.get e
        ((left input i).idxOf ends.1,(right input i).idxOf ends.2)) := by
  change (input.val.edges.filter (fun e => decide (e.1 ∈ left input i))).map _ = _
  rw [componentEdgeAddresses]
  have kept :
      ((List.finRange input.val.edges.length).filter
        (fun e => decide ((input.val.edges.get e).1 ∈ left input i))).map input.val.edges.get =
        input.val.edges.filter (fun e => decide (e.1 ∈ left input i)) := by
    change List.map input.val.edges.get (List.filter
      ((fun e : ℕ × ℕ => decide (e.1 ∈ left input i)) ∘ input.val.edges.get)
      (List.finRange input.val.edges.length)) = _
    rw [← List.filter_map,List.map_get_finRange]
  rw [← kept,List.map_map]
  rfl

/-- The numbered component code has one edge per edge address. -/
@[simp] theorem numberedComponentCode_edgeCount :
    (input.numberedComponentCode i).edges.length = (input.componentEdgeAddresses i).length := by
  rw [numberedEdges_eq,List.length_map]

/-- The emitted positions and the previous selected-edge proof carry
the same original occurrence. -/
def numberedComponentEdge :
    Fin (input.numberedComponentCode i).edges.length ≃ (selected input i).Edge :=
  (finCongr (input.numberedComponentCode_edgeCount i)).trans (input.componentEdgeNumbering i)

def retainedSource (e : (selected input i).Edge) : (selected input i).LeftVertex :=
  ⟨⟨(input.val.edges.get e.val).1,(Classical.choose input.property e.val).1⟩,e.property⟩

def retainedTarget (e : (selected input i).Edge) : (selected input i).RightVertex :=
  ⟨⟨(input.val.edges.get e.val).2,(Classical.choose input.property e.val).2⟩,
    ((selected input i).edgeClosed e.val).mp e.property⟩

/-- Each edge of the numbered component code joins the renumbered endpoints of the original edge. -/
theorem numberedComponentCode_edgeRead (e : Fin (input.numberedComponentCode i).edges.length) :
    let old := input.numberedComponentEdge i e
    (input.numberedComponentCode i).edges.get e =
      (((input.componentLeftNumbering i).symm (retainedSource input i old)).val,
        ((input.componentRightNumbering i).symm (retainedTarget input i old)).val) := by
  let old := input.numberedComponentEdge i e
  dsimp only
  rw [componentLeftNumbering_local,componentRightNumbering_local]
  have sameSize : e.val < (input.componentEdgeAddresses i).length :=
    (e.cast (input.numberedComponentCode_edgeCount i)).isLt
  have row := congrArg (fun es : List (ℕ × ℕ) => es[e.val]?) (numberedEdges_eq input i)
  rw [List.getElem?_eq_getElem e.isLt,List.getElem?_map,List.getElem?_eq_getElem sameSize] at row
  exact Option.some.inj row

/-- The numbered component code is valid. -/
theorem numberedComponentCode_valid : (input.numberedComponentCode i).Valid := by
  intro e
  rw [input.numberedComponentCode_edgeRead i e]
  exact ⟨Fin.isLt _,Fin.isLt _⟩

/-- Use the exact source occurrence and each of its endpoints under
the two faithful shore numberings. -/
def numberedComponentVertexLift :
    Fin (input.numberedComponentCode i).leftVertices ⊕ Fin (input.numberedComponentCode i).rightVertices ↪
      Fin input.val.leftVertices ⊕ Fin input.val.rightVertices :=
  ((input.componentLeftNumbering i).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩).sumMap
    ((input.componentRightNumbering i).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)

/-- The embedding of the edges of a component into the edges of the input. -/
abbrev numberedComponentEdgeLift :
    Fin (input.numberedComponentCode i).edges.length ↪ Fin input.val.edges.length :=
  (input.numberedComponentEdge i).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

/-- Lifting the source of an edge of component `i` gives the source, in the original graph, of the
    lifted edge. -/
theorem numberedComponentVertexLift_src (e : Fin (input.numberedComponentCode i).edges.length) :
    input.numberedComponentVertexLift i (((input.numberedComponentCode i).toGraph
      (input.numberedComponentCode_valid i)).src e) = (original input).src (input.numberedComponentEdgeLift i e) := by
  let old := input.numberedComponentEdge i e
  have site : (⟨((input.numberedComponentCode i).edges.get e).1,(input.numberedComponentCode_valid i e).1⟩ :
      Fin (left input i).length) = (input.componentLeftNumbering i).symm (retainedSource input i old) :=
    Fin.ext (congrArg Prod.fst (input.numberedComponentCode_edgeRead i e))
  change Sum.inl (input.componentLeftNumbering i ⟨_,_⟩).val = Sum.inl (retainedSource input i old).val
  rw [site,Equiv.apply_symm_apply]

/-- Lifting the target of an edge of component `i` gives the target, in the original graph, of the
    lifted edge. -/
theorem numberedComponentVertexLift_dst (e : Fin (input.numberedComponentCode i).edges.length) :
    input.numberedComponentVertexLift i (((input.numberedComponentCode i).toGraph
      (input.numberedComponentCode_valid i)).dst e) = (original input).dst (input.numberedComponentEdgeLift i e) := by
  let old := input.numberedComponentEdge i e
  have site : (⟨((input.numberedComponentCode i).edges.get e).2,(input.numberedComponentCode_valid i e).2⟩ :
      Fin (right input i).length) = (input.componentRightNumbering i).symm (retainedTarget input i old) :=
    Fin.ext (congrArg Prod.snd (input.numberedComponentCode_edgeRead i e))
  change Sum.inr (input.componentRightNumbering i ⟨_,_⟩).val = Sum.inr (retainedTarget input i old).val
  rw [site,Equiv.apply_symm_apply]

end SymPlGH.TwoSorted.PlaneInput
