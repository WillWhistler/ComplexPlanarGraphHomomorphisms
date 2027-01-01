module

public import SymPlGH.Problem.OldArcEndpointSites
public import PlanarHom.PlanarityLRRealizationGermPieces

/-!
# Original and inserted endpoints of ordered pieces

The two incidences of a loop stay distinct. Every other new incidence
carries the address of the cut on its own occurrence.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph


namespace OrderedEdgeCuts

variable {V E : Type*} (C : OrderedEdgeCuts E) (G : MultiGraph V E)

/-- The first piece of a cut edge starts at the edge's source. -/
@[simp] theorem graph_src_first (e : E) :
    (C.graph G).src ⟨e,0⟩ = Sum.inl (G.src e) := by
  simp [graph,vertex]

/-- The last piece of a cut edge ends at the edge's target. -/
@[simp] theorem graph_dst_last (e : E) :
    (C.graph G).dst ⟨e,Fin.last (C.count e)⟩ = Sum.inl (G.dst e) := by
  simp [graph,vertex]

private theorem vertex_at_cut (e : E) (i : Fin (C.count e)) :
    C.vertex G e i.succ.castSucc = Sum.inr ⟨e,i⟩ := by
  have first : i.succ.castSucc ≠ 0 := by simp
  have last : i.succ.castSucc ≠ Fin.last (C.count e+1) := by
    simp only [Fin.ne_iff_vne,Fin.val_castSucc,Fin.val_succ,Fin.val_last]
    omega
  unfold vertex
  rw [dite_eq_right first,dite_eq_right last]
  rfl

/-- The piece after cut `i` starts at cut vertex `i`. -/
@[simp] theorem graph_src_after_cut (e : E) (i : Fin (C.count e)) :
    (C.graph G).src ⟨e,i.succ⟩ = Sum.inr ⟨e,i⟩ :=
  C.vertex_at_cut G e i

/-- The piece before cut `i` ends at cut vertex `i`. -/
@[simp] theorem graph_dst_before_cut (e : E) (i : Fin (C.count e)) :
    (C.graph G).dst ⟨e,i.castSucc⟩ = Sum.inr ⟨e,i⟩ :=
  C.vertex_at_cut G e i

/-- An outward dart at an old vertex must be the first or last piece
of its own original directed occurrence. -/
theorem graph_dart_at_original_iff (e : E) (i : Fin (C.count e+1)) (forward : Bool) (v : V) :
    ((C.graph G).dartPair (⟨e,i⟩,forward)).1 = Sum.inl v ↔
      (G.dartPair (e,forward)).1 = v ∧ i = (if forward then 0 else Fin.last (C.count e)) := by
  cases forward
  · induction i using Fin.lastCases with
    | last => simp [dartPair]
    | cast i => simp [dartPair]
  · induction i using Fin.cases with
    | zero => simp [dartPair]
    | succ i => simp [dartPair]

end OrderedEdgeCuts

namespace ArcContactOrder

variable {V E A : Type} (row : ArcContactOrder E A)

end ArcContactOrder
end PlanarHom.MultiGraph
