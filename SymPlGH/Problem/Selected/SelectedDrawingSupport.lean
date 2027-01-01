module

public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import PlanarHom.IncidenceEmbedding

/-!
# Draw a selected subgraph on its actual vertices and edges

Restriction retains the literal point and curve of every selected
occurrence. Its support is exactly the selected geometric image.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

variable {V E : Type} {G : MultiGraph V E} (S : SelectedSubgraph G)

/-- The graph with exactly the selected vertices and occurrences. -/
def SelectedSubgraph.asGraph : MultiGraph S.vertices S.edges where
  src e := ⟨G.src e.val,S.source_mem e.val e.property⟩
  dst e := ⟨G.dst e.val,S.target_mem e.val e.property⟩

/-- Read the same incidence maps in the original supplied host. -/
def SelectedSubgraph.incidenceEmbedding : IncidenceEmbedding S.asGraph G where
  vertex := ⟨Subtype.val,Subtype.val_injective⟩
  edge := ⟨Subtype.val,Subtype.val_injective⟩
  src_eq _ := rfl
  dst_eq _ := rfl

variable (D : PlaneDrawing G)

/-- Preserve all points and curves selected in the original drawing. -/
def PlaneDrawing.restrictSelected : PlaneDrawing S.asGraph := D.pullback S.incidenceEmbedding

/-- Restriction keeps vertex points. -/
@[simp] theorem PlaneDrawing.restrictSelected_point (v : S.vertices) :
    (D.restrictSelected S).point v = D.point v.val := rfl

/-- Restriction keeps edge curves. -/
@[simp] theorem PlaneDrawing.restrictSelected_curve (e : S.edges) :
    (D.restrictSelected S).curve e = D.curve e.val := rfl

/-- The support of the restricted drawing is the image of the selected subgraph. -/
@[simp] theorem PlaneDrawing.restrictSelected_support : (D.restrictSelected S).support = D.selectedImage S := by
  ext p
  rw [D.mem_selectedImage_iff]
  constructor
  · rintro (⟨⟨v,chosen⟩,rfl⟩ | onEdge)
    · exact Or.inl ⟨v,chosen,rfl⟩
    · simp only [Set.mem_iUnion,Set.mem_range] at onEdge
      obtain ⟨⟨e,chosen⟩,t,rfl⟩ := onEdge
      exact Or.inr ⟨e,chosen,t,rfl⟩
  · rintro (⟨v,chosen,rfl⟩ | ⟨e,chosen,t,rfl⟩)
    · exact Or.inl ⟨⟨v,chosen⟩,rfl⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨e,chosen⟩,t,rfl⟩)

end PlanarHom.MultiGraph
