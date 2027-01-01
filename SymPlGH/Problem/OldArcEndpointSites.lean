module

public import SymPlGH.Problem.CommonArcContactDrawing

/-!
# Name old arc endpoints outside the physical graph

The old ends may lie at distinct points of the rim, away from all
physical vertices and curves. Add their names before decoration. The
original graph, contact rows and curve parameters keep their addresses.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

variable {V E J : Type} (G : MultiGraph V E)

/-- Add vertices with no new edges. -/
def withIsolatedSites (J : Type) : MultiGraph (V ⊕ J) E := ⟨Sum.inl ∘ G.src,Sum.inl ∘ G.dst⟩

namespace PlaneDrawing

variable {G} (D : PlaneDrawing G) (point : J → Plane)
variable (injective : Function.Injective point) (outside : ∀ j, point j ∉ D.support)

/-- Install additional named vertices at actual points off the old support. -/
def withIsolatedSites : PlaneDrawing (G.withIsolatedSites J) where
  point := Sum.elim D.point point
  point_injective := by
    rintro (v | j) (w | k) same
    · exact congrArg Sum.inl (D.point_injective same)
    · exact (outside k (Or.inl ⟨v,same⟩)).elim
    · exact (outside j (Or.inl ⟨w,same.symm⟩)).elim
    · exact congrArg Sum.inr (injective same)
  curve := D.curve
  curve_zero := D.curve_zero
  curve_one := D.curve_one
  interior_injective := D.interior_injective
  interior_avoids := by
    rintro e t ht (v | j) hit
    · exact D.interior_avoids e t ht v hit
    · exact outside j (Or.inr (mem_iUnion.mpr ⟨e,t,hit⟩))

/-- Adding isolated sites adds their points to the drawing support. -/
@[simp] theorem withIsolatedSites_support :
    (D.withIsolatedSites point injective outside).support = D.support ∪ range point := by
  ext p
  simp only [support,mem_union,mem_range,mem_iUnion,withIsolatedSites,Sum.exists,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ((v | w) | e)
    · exact Or.inl (Or.inl v)
    · exact Or.inr w
    · exact Or.inl (Or.inr e)
  · rintro ((v | e) | w)
    · exact Or.inl (Or.inl v)
    · exact Or.inr e
    · exact Or.inl (Or.inr w)

end PlaneDrawing

namespace ArcContactOrder

variable {E A : Type} (row : ArcContactOrder E A)

end ArcContactOrder

namespace ArcContactGeometry

variable {A : Type} {G : MultiGraph V E} {row : ArcContactOrder E A}
variable {D : PlaneDrawing G} (P : ArcContactGeometry row D)

/-- Retain the first and last physical point of each old arc. -/
def endpoint (p : A × Bool) : Plane := P.oldArc p.1 (if p.2 then 1 else 0)

/-- The endpoint map is injective. -/
theorem endpoint_injective : Function.Injective P.endpoint := by
  classical
  rintro ⟨a,s⟩ ⟨b,t⟩ same
  by_cases label : a = b
  · subst b
    have read := P.oldSimple a same
    cases s <;> cases t
    · rfl
    · exact (zero_ne_one read).elim
    · exact (one_ne_zero read).elim
    · rfl
  · exact (disjoint_left.mp (P.oldApart label)
      ⟨if s then 1 else 0,rfl⟩ ⟨if t then 1 else 0,same.symm⟩).elim

end ArcContactGeometry
end PlanarHom.MultiGraph
