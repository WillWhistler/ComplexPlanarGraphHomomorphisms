module

public import SymPlGH.Problem.Swept.SweptSubdivisionIncidences
public import SymPlGH.Problem.Swept.SweptCrossingRoster
/-!
# Cut the same original ribbons at the protected route events

The subdivision reads the whole pair of crossing addresses.
Each new cut retains its old directed edge and its actual route
segment. The launch arms contribute no new transverse cuts.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Polygonal

namespace SweptLinearPiece

/-- A clean meeting is symmetric. -/
theorem CleanMeeting.swap {p q : SweptLinearPiece} (clean : p.CleanMeeting q) :
    q.CleanMeeting p := by
  intro t ht s hs same
  obtain ⟨inS,inT,nonparallel⟩ := clean s hs t ht same.symm
  exact ⟨inT,inS,fun zero => nonparallel (by rwa [Polygonal.cross_swap,neg_eq_zero] at zero)⟩

private def Contact.swapped {p q : SweptLinearPiece} (h : Contact p q) : Contact q p :=
  ⟨h.second,h.first,h.secondInside,h.firstInside,
    fun zero => h.nonparallel (by rwa [Polygonal.cross_swap,neg_eq_zero] at zero),h.read.symm⟩

end SweptLinearPiece

namespace SweptSegmentChart

variable {K J : Type*} [Fintype K] [Fintype J]
  {C : Plane ≃ₜ Plane} {paths : K → Set Plane} {old : J → Set Plane}
  (routes : SweptSegmentChart C paths) (bank : SweptSegmentChart C old)

/-- A marked pair of piece addresses in the transverse roster. -/
abbrev CrossingAddress := {p : routes.Address × bank.Address // p ∈ routes.crossings bank}

variable {A : Type*} [Fintype A] (arm : A → SweptLinearPiece)

end SweptSegmentChart

namespace SweptSegmentChart

variable {V E K : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  [Fintype E] [Fintype K] {C : Plane ≃ₜ Plane} {paths : K → Set Plane}
  (routes : SweptSegmentChart C paths)
  (bank : SweptSegmentChart C (fun e : E => range (D.curve e)))

/-- The transverse route addresses give exactly the new cuts
of the original edges, including their directed positions. -/
structure RouteContactCuts where
  cuts : OrderedEdgeCuts E
  names : cuts.Cut ≃ routes.CrossingAddress bank
  original : ∀ a, (names a).val.2.1 = a.1
  reads : ∀ a, routes.crossingPoint bank (names a).prop = (cuts.drawing D).point (.inr a)
  allSeen : ∀ e t, Inside t → D.curve e t ∈ ⋃ i, paths i →
    ∃ j : Fin (cuts.count e), cuts.time e (cuts.cutIndex ⟨e,j⟩) = t
  pieces : Fintype.card cuts.Piece = Fintype.card E + (routes.crossings bank).card

namespace RouteContactCuts

variable {bank routes} (P : routes.RouteContactCuts bank)
variable {A : Type*} [Fintype A]

/-- Each retained cut still has the two directed arms of the
same old original occurrence. -/
theorem original_darts (a : routes.CrossingAddress bank) (d : Kasteleyn.Dart P.cuts.Piece) :
    ((P.cuts.graph G).dartPair d).1 = Sum.inr (P.names.symm a) ↔
      d = (⟨(P.names.symm a).1,(P.names.symm a).2.castSucc⟩,false) ∨
      d = (⟨(P.names.symm a).1,(P.names.symm a).2.succ⟩,true) :=
  P.cuts.graph_dart_at_sweepCut_iff G _ d

end RouteContactCuts
end SweptSegmentChart

end PlanarHom.MultiGraph
