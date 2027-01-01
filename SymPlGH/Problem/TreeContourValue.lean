module

public import SymPlGH.Problem.ContourTreeJoin
public import SymPlGH.Problem.Ordered.OrderedDartStar

/-!
# The value invariant of a tree contour

A disk for a set of vertices sums its internal wire colours.
Joining two vertex-disjoint pieces introduces exactly the new common
edge colour and keeps the other summations independent.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData SymPlGH.Bridge
open scoped Classical BigOperators

variable {V E C K : Type} [Fintype E] [Fintype C] [Field K] [DecidableEq E]

/-- Multiply the star weights of the chosen vertices at a pinned
assignment to the darts. -/
def contourVertexProduct (G : MultiGraph V E) (table : Dart E → Matrix C C K)
    (vertices : List V) (pins : Dart E → C) : K :=
  (vertices.map fun v => vertexStarValue G table v (fun a => pins a.val)).prod

omit [DecidableEq E] in
/-- The vertex product over a concatenation is the product of the vertex products. -/
theorem contourVertexProduct_append (G : MultiGraph V E) (table : Dart E → Matrix C C K)
    (first last : List V) (pins : Dart E → C) :
    contourVertexProduct G table (first ++ last) pins =
      contourVertexProduct G table first pins * contourVertexProduct G table last pins := by
  simp only [contourVertexProduct,List.map_append,List.prod_append]

/-- Setting a wire colour does not change the vertex product. -/
theorem contourVertexProduct_setWireColour (G : MultiGraph V E)
    (table : Dart E → Matrix C C K) (vertices : List V) (e : E)
    (outsideSrc : G.src e ∉ vertices) (outsideDst : G.dst e ∉ vertices)
    (pins : Dart E → C) (c : C) :
    contourVertexProduct G table vertices (setWireColour pins e c) =
      contourVertexProduct G table vertices pins := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro v hv
  congr 1
  funext a
  apply setWireColour_away
  rcases a with ⟨⟨f,flag⟩,host⟩
  intro same
  change f = e at same
  cases same
  cases flag
  · exact outsideDst ((show G.dst e = v from host).symm ▸ hv)
  · exact outsideSrc ((show G.src e = v from host).symm ▸ hv)

/-- The actual disk for a tree contour and its exact sum over the
internal occurrences. -/
structure TreeContourDisk (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (G : MultiGraph V E) (table : Dart E → Matrix C C K)
    (vertices : List V) (internal : List E) (word : List (Dart E)) where
  disk : OrderedGraphDisk conjugate tables word.length
  value : ∀ pins : Dart E → C,
    disk.tensor (contourAssignment word pins) =
      sumWireColours internal (contourVertexProduct G table vertices) pins

namespace TreeContourDisk

variable {conjugate : K →+* K} {tables : Set (Matrix C C K)}
  {G : MultiGraph V E} {table : Dart E → Matrix C C K}

/-- Vertex and wire summations may follow the traversal order while
the exposed word stays fixed. -/
def ofPerm {first last : List V} {internal edges : List E} {word : List (Dart E)}
    (D : TreeContourDisk conjugate tables G table first internal word)
    (vertices : first.Perm last) (wires : internal.Perm edges) :
    TreeContourDisk conjugate tables G table last edges word := by
  refine ⟨D.disk,?_⟩
  intro pins
  rw [D.value, sumWireColours_perm wires]
  apply sumWireColours_congr
  intro p
  exact (vertices.map fun v => vertexStarValue G table v (fun a => p a.val)).prod_eq

/-- A vertex with its full incidence row is the initial disk
before any of its wires have been summed. -/
theorem exists_singleVertex [DecidableEq C] (identity : 1 ∈ tables)
    (labels : ∀ a, table a ∈ tables) (v : V) (row : List (Dart E)) (nodup : row.Nodup)
    (complete : ∀ a, a ∈ row ↔ (G.dartPair a).1 = v) :
    Nonempty (TreeContourDisk conjugate tables G table [v] [] row) := by
  obtain ⟨D,hD⟩ := exists_orderedDartStar conjugate tables identity G table labels v row nodup complete
  refine ⟨⟨D,?_⟩⟩
  intro pins
  change D.tensor (fun i => pins (row.get i)) =
    sumWireColours [] (contourVertexProduct G table [v]) pins
  rw [sumWireColours_nil]
  simpa only [contourVertexProduct,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one] using hD pins

/-- Replacing a dart by its child contour adds one internal edge.
The only colour shared between the two summation problems is its
newly contracted colour. -/
theorem exists_joinChild
    {leftVertices rightVertices : List V} {leftEdges rightEdges : List E}
    (front back child : List (Dart E)) (e : E) (side : Bool)
    (distinct : leftVertices.Disjoint rightVertices) (separate : leftEdges.Disjoint rightEdges)
    (leftInternal : ∀ f ∈ leftEdges, G.src f ∈ leftVertices ∧ G.dst f ∈ leftVertices)
    (right_internal : ∀ f ∈ rightEdges, G.src f ∈ rightVertices ∧ G.dst f ∈ rightVertices)
    (frontAway : ∀ a ∈ front, a.1 ≠ e) (backAway : ∀ a ∈ back, a.1 ≠ e)
    (childAway : ∀ a ∈ child, a.1 ≠ e)
    (D : TreeContourDisk conjugate tables G table leftVertices leftEdges (front ++ (e,side) :: back))
    (R : TreeContourDisk conjugate tables G table rightVertices rightEdges ((e,!side) :: child)) :
    Nonempty (TreeContourDisk conjugate tables G table (leftVertices ++ rightVertices)
      (e :: leftEdges ++ rightEdges) (front ++ (child ++ back))) := by
  obtain ⟨joined,value⟩ := exists_childContourJoin front back child e side frontAway backAway childAway
    D.disk R.disk
  refine ⟨⟨joined,?_⟩⟩
  intro pins
  rw [value]
  simp only [D.value,R.value]
  symm
  rw [show contourVertexProduct G table (leftVertices ++ rightVertices) =
      (fun p => contourVertexProduct G table leftVertices p *
        contourVertexProduct G table rightVertices p) from
    funext (contourVertexProduct_append G table leftVertices rightVertices)]
  apply sumWireColours_join leftEdges rightEdges e separate
  · intro f hf p c
    obtain ⟨src,dst⟩ := right_internal f hf
    exact contourVertexProduct_setWireColour G table leftVertices f
      (fun here => distinct here src) (fun here => distinct here dst) p c
  · intro f hf p c
    obtain ⟨src,dst⟩ := leftInternal f hf
    exact contourVertexProduct_setWireColour G table rightVertices f
      (distinct src) (distinct dst) p c

end TreeContourDisk
end SymPlGH
