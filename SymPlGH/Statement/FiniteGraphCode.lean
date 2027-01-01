module

public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# Numbering finite multigraphs

A finite multigraph can be written as the public numeric graph code by
numbering vertices and edge occurrences. This construction retains loops,
parallel edges, and isolated vertices. A plane drawing transports to the
numbered code along the two bijections.
-/

@[expose] public section

namespace PlanarCounting.Statement

open Classical

variable {V E : Type} [Fintype V] [Fintype E]

/-- A finite multigraph with explicitly numbered vertices and edge occurrences. -/
noncomputable def MultiGraph.finiteCode (G : MultiGraph V E) : GraphCode where
  vertices := Fintype.card V
  edges := List.ofFn fun i : Fin (Fintype.card E) =>
    (((Fintype.equivFin V) (G.src ((Fintype.equivFin E).symm i))).val,
      ((Fintype.equivFin V) (G.dst ((Fintype.equivFin E).symm i))).val)

/-- The finite code has one vertex per vertex of the graph. -/
@[simp] theorem MultiGraph.finiteCode_vertices (G : MultiGraph V E) :
    G.finiteCode.vertices = Fintype.card V := rfl

/-- The finite code of a multigraph has one entry per edge. -/
@[simp] theorem MultiGraph.finiteCode_edges_length (G : MultiGraph V E) :
    G.finiteCode.edges.length = Fintype.card E := by
  simp [MultiGraph.finiteCode]

/-- The edge number of each original edge occurrence. -/
noncomputable def MultiGraph.finiteCodeEdgeEquiv (G : MultiGraph V E) :
    E ≃ Fin G.finiteCode.edges.length :=
  (Fintype.equivFin E).trans (finCongr G.finiteCode_edges_length.symm)

/-- The finite edge equivalence is the canonical numbering. -/
@[simp] theorem MultiGraph.finiteCodeEdgeEquiv_val (G : MultiGraph V E)
    (e : E) :
    (G.finiteCodeEdgeEquiv e).val = (Fintype.equivFin E e).val := rfl

/-- The inverse finite edge equivalence is the inverse canonical numbering. -/
@[simp] theorem MultiGraph.finiteCodeEdgeEquiv_symm (G : MultiGraph V E)
    (e : Fin G.finiteCode.edges.length) :
    G.finiteCodeEdgeEquiv.symm e =
      (Fintype.equivFin E).symm
        ((finCongr G.finiteCode_edges_length) e) := rfl

/-- The indexed edge in the public list has the original endpoints. -/
theorem MultiGraph.finiteCode_get (G : MultiGraph V E) (e : E) :
    G.finiteCode.edges.get (G.finiteCodeEdgeEquiv e) =
      (((Fintype.equivFin V) (G.src e)).val,
        ((Fintype.equivFin V) (G.dst e)).val) := by
  change (List.ofFn fun i : Fin (Fintype.card E) =>
    (((Fintype.equivFin V) (G.src ((Fintype.equivFin E).symm i))).val,
      ((Fintype.equivFin V) (G.dst ((Fintype.equivFin E).symm i))).val)).get
        (Fin.cast G.finiteCode_edges_length.symm (Fintype.equivFin E e)) = _
  rw [List.get_ofFn]
  apply congrArg (fun edge : E =>
    (((Fintype.equivFin V) (G.src edge)).val,
      ((Fintype.equivFin V) (G.dst edge)).val))
  apply (Fintype.equivFin E).injective
  apply Fin.ext
  simp only [Equiv.apply_symm_apply, Fin.val_cast]
  exact Fin.val_cast _ _

/-- The generated endpoint list stays inside its declared vertex range. -/
theorem MultiGraph.finiteCode_valid (G : MultiGraph V E) :
    G.finiteCode.Valid := by
  intro e
  obtain ⟨edge, rfl⟩ := G.finiteCodeEdgeEquiv.surjective e
  rw [G.finiteCode_get]
  exact ⟨(Fintype.equivFin V _).isLt,
    (Fintype.equivFin V _).isLt⟩

/-- Reading the code is exactly relabeling the original graph. -/
theorem MultiGraph.finiteCode_toGraph (G : MultiGraph V E) :
    G.finiteCode.toGraph G.finiteCode_valid =
      G.relabel (Fintype.equivFin V) G.finiteCodeEdgeEquiv := by
  apply congrArg₂ MultiGraph.mk
  · funext i
    obtain ⟨e, rfl⟩ := G.finiteCodeEdgeEquiv.surjective i
    apply Fin.ext
    simpa [GraphCode.toGraph, MultiGraph.relabel] using
      congrArg Prod.fst (G.finiteCode_get e)
  · funext i
    obtain ⟨e, rfl⟩ := G.finiteCodeEdgeEquiv.surjective i
    apply Fin.ext
    simpa [GraphCode.toGraph, MultiGraph.relabel] using
      congrArg Prod.snd (G.finiteCode_get e)

/-- A plane finite graph gives an official public plane-graph input. -/
noncomputable def MultiGraph.finitePlaneInput (G : MultiGraph V E)
    (h : G.IsPlane) : PlaneGraphInput := by
  refine ⟨G.finiteCode, G.finiteCode_valid, ?_⟩
  rw [G.finiteCode_toGraph]
  exact h.relabel (Fintype.equivFin V) G.finiteCodeEdgeEquiv

end PlanarCounting.Statement
