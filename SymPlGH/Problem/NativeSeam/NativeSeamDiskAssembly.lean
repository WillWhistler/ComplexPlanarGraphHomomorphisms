module

public import SymPlGH.Problem.NativeSeam.NativeSeamConnectors
public import SymPlGH.Problem.NativeSeam.NativeSeamDrawingRestriction

/-!
# Draw native seams from separated piece regions

A connector has its two specified socket vertices as endpoints.
Its interior lies outside every piece. Disjoint piece supports
and disjoint connector interiors give a drawing of the literal
detached occurrence graph before contracting the connectors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
    (A : NativeSeamGraph P Port Wire)
    (ends : ((c : C) × Port c) ≃ Wire × Bool)

/-- The local vertices of the coupons are the detached vertices. -/
def detachedAddresses : ((c : C) × A.Local c) ≃ A.DetachedVertex :=
  (Equiv.sigmaCongrRight (fun c => (SymPlGH.orderedPortVertexEquiv (A.ports c)).symm)).trans
    ((Equiv.sigmaSumDistrib Port A.Private).trans (ends.sumCongr (Equiv.refl _)))

/-- Detached addresses read the detached vertices. -/
@[simp] theorem detachedAddresses_mk (c : C) (v : A.Local c) :
    A.detachedAddresses ends ⟨c,v⟩ = A.detachedVertex ends c v := by
  unfold detachedAddresses detachedVertex
  simp only [Equiv.trans_apply,Equiv.sigmaCongrRight_apply]
  rcases (SymPlGH.orderedPortVertexEquiv (A.ports c)).symm v with p | p <;> rfl

theorem detachedAddresses_port (w : Wire) (bit : Bool) :
    let p := ends.symm (w,bit)
    (A.detachedAddresses ends).symm (.inl (w,bit)) = ⟨p.1,A.ports p.1 p.2⟩ := by
  intro p
  apply (A.detachedAddresses ends).injective
  rw [Equiv.apply_symm_apply,A.detachedAddresses_mk,A.detachedVertex_port]
  exact congrArg Sum.inl (ends.apply_symm_apply _).symm

/-- The actual geometry required before identifying the matched ports. -/
structure ConnectorPlacement where
  region : C → Set Plane
  separated : ∀ c d, c ≠ d → Disjoint (region c) (region d)
  piece : ∀ c, PlaneDrawing (A.localGraph c)
  points : ∀ c v, (piece c).point v ∈ region c
  interiors : ∀ c e t, Inside t → (piece c).curve e t ∈ region c
  connector : Wire → C(unitInterval,Plane)
  endsAt : ∀ w bit,
    let p := ends.symm (w,bit)
    connector w (if bit then 1 else 0) = (piece p.1).point (A.ports p.1 p.2)
  separate_connectors : ∀ w z s t, Inside s → Inside t →
    connector w s = connector z t → w = z ∧ s = t
  avoid_pieces : ∀ w t, Inside t → ∀ c, connector w t ∉ region c

variable (L : A.ConnectorPlacement ends)

def pointAt (v : (c : C) × A.Local c) : Plane :=
  (L.piece v.1).point v.2

theorem pointAt_injective : Function.Injective (pointAt A ends L) := by
  rintro ⟨c,v⟩ ⟨d,w⟩ read
  by_cases same : c = d
  · subst d
    exact congrArg (Sigma.mk c) ((L.piece c).point_injective read)
  · have member := L.points c v
    have other := L.points d w
    rw [show (L.piece c).point v = (L.piece d).point w from read] at member
    exact False.elim (Set.disjoint_left.mp (L.separated c d same) member other)

def oldCurve (e : A.Edge) : C(unitInterval,Plane) :=
  (L.piece e.1).curve e.2

theorem oldCurve_interior (e f : A.Edge) (s t : unitInterval) (hs : Inside s) (ht : Inside t)
    (read : oldCurve A ends L e s = oldCurve A ends L f t) : e = f ∧ s = t := by
  rcases e with ⟨c,e⟩
  rcases f with ⟨d,f⟩
  by_cases same : c = d
  · subst d
    obtain ⟨edge,time⟩ := (L.piece c).interior_injective e f s t hs ht read
    exact ⟨congrArg (Sigma.mk c) edge,time⟩
  · have member := L.interiors c e s hs
    rw [show (L.piece c).curve e s = (L.piece d).curve f t from read] at member
    exact False.elim (Set.disjoint_left.mp (L.separated c d same) member (L.interiors d f t ht))

theorem NativeSeamDiskAssembly.oldCurve_avoids (e : A.Edge) (t : unitInterval) (ht : Inside t)
    (v : (c : C) × A.Local c) : oldCurve A ends L e t ≠ pointAt A ends L v := by
  rcases e with ⟨c,e⟩
  rcases v with ⟨d,v⟩
  by_cases same : c = d
  · subst d
    exact (L.piece c).interior_avoids e t ht v
  · intro read
    have member := L.interiors c e t ht
    rw [show (L.piece c).curve e t = (L.piece d).point v from read] at member
    exact Set.disjoint_left.mp (L.separated c d same) member (L.points d v)
open NativeSeamDiskAssembly

/-- Draw the local graphs and the auxiliary connective arcs
without changing any occurrence or assigning any new label. -/
def detachedDrawing : PlaneDrawing (A.detachedGraph ends) where
  point := pointAt A ends L ∘ (A.detachedAddresses ends).symm
  point_injective := (pointAt_injective A ends L).comp (A.detachedAddresses ends).symm.injective
  curve := Sum.elim (oldCurve A ends L) L.connector
  curve_zero := by
    intro e
    rcases e with e | w
    · change _ = pointAt A ends L ((A.detachedAddresses ends).symm
        (A.detachedVertex ends e.1 ((A.localGraph e.1).src e.2)))
      rw [← A.detachedAddresses_mk,Equiv.symm_apply_apply]
      exact (L.piece e.1).curve_zero e.2
    · change L.connector w 0 = pointAt A ends L ((A.detachedAddresses ends).symm (.inl (w,false)))
      rw [A.detachedAddresses_port ends]
      exact L.endsAt w false
  curve_one := by
    intro e
    rcases e with e | w
    · change _ = pointAt A ends L ((A.detachedAddresses ends).symm
        (A.detachedVertex ends e.1 ((A.localGraph e.1).dst e.2)))
      rw [← A.detachedAddresses_mk,Equiv.symm_apply_apply]
      exact (L.piece e.1).curve_one e.2
    · change L.connector w 1 = pointAt A ends L ((A.detachedAddresses ends).symm (.inl (w,true)))
      rw [A.detachedAddresses_port ends]
      exact L.endsAt w true
  interior_injective := by
    intro e f s t hs ht read
    rcases e with e | w <;> rcases f with f | z
    · obtain ⟨edge,time⟩ := oldCurve_interior A ends L e f s t hs ht read
      exact ⟨congrArg Sum.inl edge,time⟩
    · have member := L.interiors e.1 e.2 s hs
      rw [show (L.piece e.1).curve e.2 s = L.connector z t from read] at member
      exact False.elim (L.avoid_pieces z t ht e.1 member)
    · have member := L.interiors f.1 f.2 t ht
      rw [show (L.piece f.1).curve f.2 t = L.connector w s from read.symm] at member
      exact False.elim (L.avoid_pieces w s hs f.1 member)
    · obtain ⟨rail,time⟩ := L.separate_connectors w z s t hs ht read
      exact ⟨congrArg Sum.inr rail,time⟩
  interior_avoids := by
    intro e t ht v
    let pos := (A.detachedAddresses ends).symm v
    rcases e with e | w
    · exact oldCurve_avoids A ends L e t ht pos
    · intro read
      have member := L.points pos.1 pos.2
      rw [← show L.connector w t = (L.piece pos.1).point pos.2 from read] at member
      exact L.avoid_pieces w t ht pos.1 member

variable [Fintype C] [Fintype Wire]

include L in
/-- A connector placement gives compatible drawings of the native seams. -/
theorem compatibleDrawings_of_connectorPlacement
    (wire_at : ∀ c p, (ends ⟨c,p⟩).1 = A.seam c p)
    (noRepeated : ∀ c, Function.Injective (A.seam c)) :
    Nonempty A.CompatibleDrawings := by
  obtain ⟨D⟩ := A.planar_of_detached ends wire_at ⟨A.detachedDrawing ends L⟩
  exact ⟨A.restrictDrawing noRepeated D⟩

end SymPlGH.TwoSorted.NativeSeamGraph
