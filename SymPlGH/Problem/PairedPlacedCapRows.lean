module

public import SymPlGH.Problem.AlignMeasuredCapRows

/-!
# Build paired rows at the same original cap addresses

The two actual strip families have measured cap centres in the
same oriented cyclic order. A single reflection flag per strip
relates its physical cap directions at both original ends.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval PlaneDrawing RibbonDrawing Kasteleyn CirclePoleChart

variable {J : Type*} {H : Plane ≃ₜ Plane} {cap : J → C(I,Plane)}

namespace PlaneDrawing

variable {V E : Type} {G : MultiGraph V E}

variable {D : PlaneDrawing G} {U : V → Set Plane}
variable {C : ∀ v, ExactDrawingVertexDisk D v (U v)} {R : E → Set Plane}

/-- The literal incident cap of the named original dart. -/
def outgoingRibbonCap (S : ∀ e, ExactDrawingEdgeStrip C e (R e)) (v : V)
    (a : {a : Dart E // (G.dartPair a).1 = v}) : C(I,Plane) :=
  (S a.val.1).capArc a.val.2

/-- Every outgoing ribbon cap lies on the boundary of the vertex disk. -/
theorem outgoingRibbonCap_onRim (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
    (v : V) (a : {a : Dart E // (G.dartPair a).1 = v}) (t : I) :
    outgoingRibbonCap S v a t ∈ frontier (C v).disk := by
  rcases a with ⟨⟨e,b⟩,site⟩
  change (G.dartPair (e,b)).1 = v at site
  subst v
  exact (S e).capArc_on_frontier b t

/-- The centre clock is the physical original dart's cut point. -/
theorem placedRibbonCapCentre_read (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
    (v : V) (row : NumberedRimCapMeasure (C v).chart (outgoingRibbonCap S v))
    (a : {a : Dart E // (G.dartPair a).1 = v}) :
    roundRimTraversal (C v).chart row.base (row.labelCentre a) = D.dartPath a.val ((C v).cut a) := by
  rw [← row.labelCentre_read]
  rcases a with ⟨⟨e,b⟩,site⟩
  change (G.dartPair (e,b)).1 = v at site
  subst v
  exact (S e).capArc_half b

/-- Every vertex of a finite exact strip family has a measured
cap clock row in its chosen chart. -/
theorem exists_placedRibbonCapMeasure [Finite E] (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
    (apart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip) (v : V) :
    Nonempty (NumberedRimCapMeasure (C v).chart (outgoingRibbonCap S v)) :=
  exists_numberedRimCapMeasure (C v).chart (outgoingRibbonCap S v)
    (fun a => (S a.val.1).capArc_injective a.val.2) (outgoingRibbonCap_onRim S v)
    (pairwise_disjoint_outgoingCapArcs S apart v)

variable {D₀ D₁ : PlaneDrawing G} {U₀ U₁ : V → Set Plane} {R₀ R₁ : E → Set Plane}
variable {C₀ : ∀ v, ExactDrawingVertexDisk D₀ v (U₀ v)}
variable {C₁ : ∀ v, ExactDrawingVertexDisk D₁ v (U₁ v)}

end PlaneDrawing

end PlanarHom.MultiGraph
