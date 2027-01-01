module

public import SymPlGH.Problem.OldArcEndpointSites

/-!
# Add the same labelled rim to several decorated drawings

Each supplied rim arc has the same parametrization in every drawing.
Its endpoints are the matching named sites, and its interior is clear
of each decorated support and of the interiors of other rim arcs.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval

variable {V E J S : Type} {G : MultiGraph V E} (D : S → PlaneDrawing G)
variable (src dst : J → V) (rim : J → C(I,Plane))
variable (start : ∀ s j, rim j 0 = (D s).point (src j))
variable (finish : ∀ s j, rim j 1 = (D s).point (dst j))
variable (simple : ∀ j, InjOn (rim j) {t : I | Inside t})
variable (clear : ∀ s j t, Inside t → rim j t ∉ (D s).support)
variable (apart : Pairwise (fun i j => Disjoint (rim i '' {t : I | Inside t}) (rim j '' {t : I | Inside t})))

/-- Both curves and names of the added rim occurrences are fixed. -/
def withCommonRim (s : S) : PlaneDrawing (G.withArcs src dst) :=
  (D s).withArcs src dst rim (start s) (finish s) simple (clear s) apart

/-- Adding a common rim keeps the vertex points. -/
@[simp] theorem withCommonRim_point (s : S) (v : V) :
    (withCommonRim D src dst rim start finish simple clear apart s).point v = (D s).point v := rfl

/-- Adding a common rim keeps the curves of old edges. -/
@[simp] theorem withCommonRim_oldCurve (s : S) (e : E) :
    (withCommonRim D src dst rim start finish simple clear apart s).curve (.inl e) = (D s).curve e := rfl

/-- The same rim curve occurs with the same direction and parameter in
all drawings in the common graph. -/
@[simp] theorem withCommonRim_boundaryCurve (s : S) (e : J) :
    (withCommonRim D src dst rim start finish simple clear apart s).curve (.inr e) = rim e := rfl

end PlanarHom.MultiGraph.PlaneDrawing
