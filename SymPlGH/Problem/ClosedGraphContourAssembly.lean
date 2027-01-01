module

public import SymPlGH.Problem.CompleteTreeContour
public import SymPlGH.Problem.LabelledGraphComponents
public import SymPlGH.Problem.ClosedGraphSUnits

/-!
# Graph norm assemblies from the connected contours

The computed component codes retain every labelled occurrence. The
certified contour of each connected component gives its scalar
assembly, and juxtaposition gives the product of these scalars.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity
open scoped Classical BigOperators

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]

/-- The connected contour construction acts on a numbered graph
with a checked support component and its original occurrence tables. -/
def ConnectedTreeContourExistence (conjugate : K →+* K) (tables : Set (Matrix C C K)) : Prop :=
  ∀ (g : MixedCode) {b : ℕ} (valid : g.Valid b 0), (g.toMultiGraph valid).Planar →
    (PlanarHom.GraphComponentCode.support g).Connected →
    ∀ W : Fin g.edges.length → Matrix C C K, (∀ e, W e ∈ tables) →
      Nonempty (CompleteTreeContour conjugate tables (g.toMultiGraph valid) W)

omit [DecidableEq C] in
private theorem normAssembly_one (conjugate : K →+* K) (tables : Set (Matrix C C K)) :
    OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables) 0
      (fun _ => 1) := by
  apply OrderedGraphNormAssembly.primitive
  simp [tensorSquaredNorm, graphPrimitiveNorms]

omit [DecidableEq C] in
/-- The product of scalar contraction certificates is their
zero-port juxtaposition, including the empty product. -/
theorem normAssembly_scalar_finsetProduct (conjugate : K →+* K)
    (tables : Set (Matrix C C K)) {ι : Type} (indices : Finset ι) (value : ι → K)
    (assembled : ∀ i ∈ indices,
      OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables) 0
        (fun _ => value i)) :
    OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables) 0
      (fun _ => ∏ i ∈ indices, value i) := by
  induction indices using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact normAssembly_one conjugate tables
  | @insert i rest outside ih =>
    simp only [Finset.prod_insert outside]
    exact .juxtapose (assembled i (Finset.mem_insert_self _ _))
      (ih (fun j member => assembled j (Finset.mem_insert_of_mem member)))

variable {V E : Type} [Fintype V] [Fintype E]

omit [DecidableEq C] in
private theorem normAssembly_emptyColours [IsEmpty C] (conjugate : K →+* K)
    (tables : Set (Matrix C C K)) (G : MultiGraph V E) (W : E → Matrix C C K) :
    OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables) 0
      (fun _ => labelledPlaneGraphValue G W) := by
  rcases isEmpty_or_nonempty V with empty | vertices
  · let _ : IsEmpty V := empty
    let _ : IsEmpty E := ⟨fun e => isEmptyElim (G.src e)⟩
    have value : labelledPlaneGraphValue G W = 1 := by
      simp [labelledPlaneGraphValue, GHStatement.labelledMultigraphValue]
    simp only [value]
    exact normAssembly_one conjugate tables
  · let _ : IsEmpty (V → C) := ⟨fun f => isEmptyElim (f (Classical.choice vertices))⟩
    have value : labelledPlaneGraphValue G W = 0 := by
      simp [labelledPlaneGraphValue, GHStatement.labelledMultigraphValue]
    simp only [value]
    apply OrderedGraphNormAssembly.primitive
    simp [tensorSquaredNorm, graphPrimitiveNorms, Fintype.card_eq_zero]

/-- A connected contour constructor suffices for every closed
plane graph on the same finite palette. -/
theorem labelledPlaneGraphValue_normAssembly_of_connectedContours
    (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (connectedContours : ConnectedTreeContourExistence conjugate tables)
    (G : MultiGraph V E) (W : E → Matrix C C K) (plane : G.Planar)
    (labels : ∀ e, W e ∈ tables) :
    OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables) 0
      (fun _ => labelledPlaneGraphValue G W) := by
  rcases isEmpty_or_nonempty C with empty | colours
  · let _ : IsEmpty C := empty
    exact normAssembly_emptyColours conjugate tables G W
  · let _ : Nonempty C := colours
    simp only [labelledPlaneGraphValue_eq_componentProduct G W]
    apply normAssembly_scalar_finsetProduct
    intro j _
    obtain ⟨D⟩ := connectedContours (occurrenceComponentCode G j)
      (occurrenceComponentCode_valid G j) (occurrenceComponent_planar G plane j)
      (occurrenceComponentCode_connected G j) (W ∘ occurrenceComponentEdge G j)
      (fun e => labels (occurrenceComponentEdge G j e))
    exact D.norm_assembly

/-- The closed-value interface used by the all-arity norm-group
bound follows from the same connected contour construction. -/
theorem closedPlaneGraphValue_normAssembly_of_connectedContours
    (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (connectedContours : ConnectedTreeContourExistence conjugate tables)
    (z : K) (actual : z ∈ closedPlaneGraphValues tables) :
    OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables) 0
      (fun _ => z) := by
  obtain ⟨V,E,_,_,G,plane,W,labels,rfl⟩ := actual
  exact labelledPlaneGraphValue_normAssembly_of_connectedContours conjugate tables
    connectedContours G W plane labels

end SymPlGH
