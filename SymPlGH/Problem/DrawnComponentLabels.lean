module

public import PlanarHom.PlanarNeighborhoods
public import PlanarHom.PottsRandomCluster

/-!
# Numbered components of a finite drawing

A label constant along every actual edge is constant on the support
component of any vertex. The two closed parts include isolated sites.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval

variable {V E : Type} [Finite V] [Finite E] {G : MultiGraph V E} (D : PlaneDrawing G)

section ConnectedSupport

variable {V₀ E₀ : Type} {G₀ : MultiGraph V₀ E₀} [Fintype E₀] (drawing : PlaneDrawing G₀)

/-- A connected incidence graph has preconnected support on every actual drawing. -/
theorem support_isPreconnected_of_connected (root : V₀)
    (connected : ∀ u v, G₀.componentSetoid Finset.univ u v) : IsPreconnected drawing.support := by
  let region := connectedComponentIn drawing.support (drawing.point root)
  have vertex_mem (v : V₀) : drawing.point v ∈ drawing.support := Or.inl ⟨v,rfl⟩
  have curve_mem (e : E₀) : range (drawing.curve e) ⊆ drawing.support := fun z hit =>
    Or.inr (mem_iUnion.mpr ⟨e,hit⟩)
  have fromSource (e : E₀) :
      range (drawing.curve e) ⊆ connectedComponentIn drawing.support (drawing.point (G₀.src e)) :=
    (isPreconnected_range (drawing.curve e).continuous).subset_connectedComponentIn
      ⟨0,drawing.curve_zero e⟩ (curve_mem e)
  have same (u v : V₀) : connectedComponentIn drawing.support (drawing.point u) =
      connectedComponentIn drawing.support (drawing.point v) := by
    have reach := connected u v
    induction reach with
    | rel u v edge =>
      obtain ⟨e,_,rfl,rfl⟩ := edge
      exact connectedComponentIn_eq (fromSource e ⟨1,drawing.curve_one e⟩)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  have inside : drawing.support ⊆ region := by
    rintro _ (⟨v,rfl⟩ | onCurve)
    · rw [show region = connectedComponentIn drawing.support (drawing.point v) from same root v]
      exact mem_connectedComponentIn (vertex_mem v)
    · obtain ⟨e,hit⟩ := mem_iUnion.mp onCurve
      rw [show region = connectedComponentIn drawing.support (drawing.point (G₀.src e)) from same root _]
      exact fromSource e hit
  have exactRegion : region = drawing.support :=
    (connectedComponentIn_subset _ _).antisymm inside
  exact exactRegion ▸ isPreconnected_connectedComponentIn

end ConnectedSupport

end PlanarHom.MultiGraph.PlaneDrawing
