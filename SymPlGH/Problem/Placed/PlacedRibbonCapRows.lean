module

public import SymPlGH.Problem.Ribbon.RibbonCapContacts
public import SymPlGH.Problem.Ribbon.RibbonRimBasepoint

/-!
# A fresh vertex-circle basepoint for the placed caps

Different strips give disjoint cap intervals. A loop gives two
different cap intervals on its single endpoint disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn Set unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {R : E → Set Plane}

/-- The cap arcs of an edge strip lie in its closed strip. -/
theorem ExactDrawingEdgeStrip.capArc_mem_closedStrip {e : E} (S : ExactDrawingEdgeStrip C e (R e))
    (atSource : Bool) (t : I) : S.capArc atSource t ∈ S.closedStrip := by
  let v := (G.dartPair (e,atSource)).1
  have atCap : S.capArc atSource t ∈
      ⋃ a : {a : Bool // (G.dartPair (e,a)).1 = v}, range (S.capArc a.val) :=
    mem_iUnion_of_mem ⟨atSource,rfl⟩ (mem_range_self t)
  rw [← S.closedStrip_inter_vertexDisk v] at atCap
  exact atCap.1

/-- Distinct labelled cap curves at a vertex have disjoint ranges,
including the two cap intervals of an original loop. -/
theorem pairwise_disjoint_outgoingCapArcs (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
    (stripApart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip) (v : V) :
    Pairwise fun a b : {a : Dart E // (G.dartPair a).1 = v} =>
      Disjoint (range ((S a.val.1).capArc a.val.2)) (range ((S b.val.1).capArc b.val.2)) := by
  rintro ⟨⟨e,b⟩,left⟩ ⟨⟨f,c⟩,right⟩ different
  apply disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ⟨s,same⟩
  change (S f).capArc c s = (S e).capArc b t at same
  by_cases edgeEq : e = f
  · subst f
    have position :
        (if c then (0 : ℝ) else 1) = if b then 0 else 1 :=
      congrArg Prod.fst ((S e).chart.injective same)
    have bc : b = c := by
      cases b <;> cases c
      · rfl
      · exact (zero_ne_one (show (0 : ℝ) = 1 from position)).elim
      · exact (one_ne_zero (show (1 : ℝ) = 0 from position)).elim
      · rfl
    subst c
    exact different rfl
  · exact disjoint_left.mp (stripApart edgeEq) ((S e).capArc_mem_closedStrip b t)
      (same ▸ (S f).capArc_mem_closedStrip c s)

end PlanarHom.MultiGraph.PlaneDrawing
