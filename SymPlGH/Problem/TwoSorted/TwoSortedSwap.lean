module

public import SymPlGH.Problem.Two.TwoSorted
public import SymPlGH.Statement.PlaneGraphRelabel
public import SymPlGH.Statement.PlaneGraphReverse

/-!
# Swapping the shores of a two-sorted plane graph

The new left shore is the old right shore. Every edge occurrence is
reversed, with its position in the edge list retained.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical

/-- The graph code with its two shores exchanged. -/
def GraphCode.swapShores (g : GraphCode) : GraphCode where
  leftVertices := g.rightVertices
  rightVertices := g.leftVertices
  edges := g.edges.map Prod.swap

/-- Swapping shores twice returns the graph code. -/
theorem GraphCode.swapShores_swapShores (g : GraphCode) :
    g.swapShores.swapShores = g := by
  cases g with
  | mk leftVertices rightVertices edges =>
      simp [GraphCode.swapShores, List.map_map, Function.comp_def]

/-- Swapping shores is injective on graph codes. -/
theorem GraphCode.swapShores_injective :
    Function.Injective GraphCode.swapShores :=
  (Function.LeftInverse.injective GraphCode.swapShores_swapShores)

/-- Swapping shores swaps the endpoints of every edge. -/
theorem GraphCode.swapShores_get (g : GraphCode)
    (edge : Fin g.swapShores.edges.length) :
    g.swapShores.edges.get edge =
      Prod.swap (g.edges.get ⟨edge.val, by
        simpa [GraphCode.swapShores] using edge.isLt⟩) := by
  change (g.edges.map Prod.swap).get edge = _
  have hget : (g.edges.map Prod.swap).get
      ⟨edge.val, by simpa [GraphCode.swapShores] using edge.isLt⟩ =
      Prod.swap (g.edges.get ⟨edge.val, by
        simpa [GraphCode.swapShores] using edge.isLt⟩) := by
    rw [List.get_eq_getElem, List.getElem_map, List.get_eq_getElem]
  exact hget

/-- Swapping shores keeps a graph code valid. -/
theorem GraphCode.swapShores_valid (g : GraphCode)
    (h : g.Valid) : g.swapShores.Valid := by
  intro edge
  have hOriginal := h ⟨edge.val, by
    simpa [GraphCode.swapShores] using edge.isLt⟩
  change (g.swapShores.edges.get edge).1 < g.rightVertices ∧
    (g.swapShores.edges.get edge).2 < g.leftVertices
  rw [g.swapShores_get edge]
  exact hOriginal.symm

/-- The edges of a graph code and of its shore swap correspond. -/
def GraphCode.swapShoresEdgeEquiv (g : GraphCode) :
    Fin g.edges.length ≃ Fin g.swapShores.edges.length where
  toFun edge := ⟨edge.val, by simp [GraphCode.swapShores]⟩
  invFun edge := ⟨edge.val, by
    simpa [GraphCode.swapShores] using edge.isLt⟩
  left_inv edge := by apply Fin.ext; rfl
  right_inv edge := by apply Fin.ext; rfl

/-- The graph of the swapped code is the reversed graph with relabelled vertices and edges. -/
theorem GraphCode.swapShores_graph (g : GraphCode)
    (h : g.Valid) :
    g.swapShores.toGraph (g.swapShores_valid h) =
      ((g.toGraph h).reverse).relabel
        (Equiv.sumComm _ _) g.swapShoresEdgeEquiv := by
  unfold GraphCode.toGraph MultiGraph.relabel MultiGraph.reverse
  congr 1 <;> funext edge
  · change Sum.inl _ = Sum.inl _
    congr 1
    apply Fin.ext
    simpa [GraphCode.swapShoresEdgeEquiv,
      List.get_eq_getElem] using
        congrArg Prod.fst (g.swapShores_get edge)
  · change Sum.inr _ = Sum.inr _
    congr 1
    apply Fin.ext
    simpa [GraphCode.swapShoresEdgeEquiv,
      List.get_eq_getElem] using
        congrArg Prod.snd (g.swapShores_get edge)

/-- Swapping shores keeps the graph plane. -/
theorem PlaneInput.swapShores_plane (input : PlaneInput) :
    ∃ h : input.val.swapShores.Valid,
      (input.val.swapShores.toGraph h).IsPlane := by
  let g := input.val
  let h : g.Valid := Classical.choose input.property
  refine ⟨g.swapShores_valid h, ?_⟩
  rw [g.swapShores_graph h]
  exact ((Classical.choose_spec input.property).reverse).relabel
    (Equiv.sumComm _ _) g.swapShoresEdgeEquiv

/-- The plane input with its two shores exchanged. -/
noncomputable def PlaneInput.swapShores (input : PlaneInput) :
    PlaneInput := ⟨input.val.swapShores, input.swapShores_plane⟩

/-- Swapping shores twice returns the plane input. -/
theorem PlaneInput.swapShores_swapShores (input : PlaneInput) :
    input.swapShores.swapShores = input := by
  apply Subtype.ext
  exact input.val.swapShores_swapShores

/-- Swapping shores is injective on plane inputs. -/
theorem PlaneInput.swapShores_injective :
    Function.Injective PlaneInput.swapShores :=
  (Function.LeftInverse.injective PlaneInput.swapShores_swapShores)

/-- The presentation with its shores exchanged: the transposed block and the swapped field lists. -/
def Presentation.transpose {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Presentation rightColours leftColours where
  field := P.field
  block right left := P.block left right
  leftFields := P.rightFields
  rightFields := P.leftFields

/-- Swapping shores and transposing the block only reindexes the two
assignment sums and reverses each edge occurrence. -/
theorem bareValue_transpose_swapShores
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    bareValue P.transpose input.swapShores = bareValue P input := by
  classical
  unfold bareValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro leftAssignment _
  apply Finset.sum_congr rfl
  intro rightAssignment _
  symm
  apply Fintype.prod_equiv input.val.swapShoresEdgeEquiv
  intro edge
  dsimp [Presentation.transpose]
  congr 1
  · apply congrArg leftAssignment
    apply Fin.ext
    simpa [PlaneInput.swapShores, GraphCode.swapShoresEdgeEquiv,
      List.get_eq_getElem] using
        (congrArg Prod.snd (input.val.swapShores_get
          (input.val.swapShoresEdgeEquiv edge))).symm
  · apply congrArg rightAssignment
    apply Fin.ext
    simpa [PlaneInput.swapShores, GraphCode.swapShoresEdgeEquiv,
      List.get_eq_getElem] using
        (congrArg Prod.fst (input.val.swapShores_get
          (input.val.swapShoresEdgeEquiv edge))).symm

end SymPlGH.TwoSorted
