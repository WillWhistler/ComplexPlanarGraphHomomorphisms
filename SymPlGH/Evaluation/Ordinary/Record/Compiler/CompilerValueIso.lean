module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueWalkGraph
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueReplay
public import SymPlGH.Geometry.PlaneTreeTables

/-!
# The graph of a walk is the input graph

Lemma 17.26 (the tree), Theorem 17.23. A naming of the graph of a walk by an input graph
(`WalkIso`): a bijection of the vertices and a bijection of the edges matching the ends up to the
order. For a symmetric edge matrix the homomorphism sums of the two graphs agree (`sum_walkIso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry PlanarCounting.Statement

variable {steps : List WalkStep} (hv : ValidWalk steps) (hl : LegsPaired steps)

/-- **A naming of the graph of a walk by an input graph**: bijections of the vertices and of the
edges, the ends of each edge matched up to the order. -/
structure WalkIso (g : GraphCode) (h : g.Valid) where
  /-- The vertices. -/
  vert : Fin (vertexCountN steps) ≃ Fin g.vertices
  /-- The edges. -/
  edge : OutPos steps ≃ Fin g.edges.length
  /-- The ends of each edge. -/
  ends : ∀ j, (vert ((walkGraph hv hl).src j) = (g.toGraph h).src (edge j) ∧
      vert ((walkGraph hv hl).dst j) = (g.toGraph h).dst (edge j)) ∨
    (vert ((walkGraph hv hl).src j) = (g.toGraph h).dst (edge j) ∧
      vert ((walkGraph hv hl).dst j) = (g.toGraph h).src (edge j))

/-- **The homomorphism sums of the walk graph and of the input graph agree** for a symmetric edge
matrix. -/
theorem sum_walkIso {g : GraphCode} {h : g.Valid} (I : WalkIso hv hl g h) {X R : Type} [Fintype X]
    [DecidableEq X] [CommSemiring R] (M : X → X → R) (hM : ∀ x y, M x y = M y x) :
    ∑ τ : Fin (vertexCountN steps) → X,
        ∏ e : OutPos steps, M (τ ((walkGraph hv hl).src e)) (τ ((walkGraph hv hl).dst e)) =
      ∑ τ : Fin g.vertices → X, ∏ e : Fin g.edges.length,
        M (τ ((g.toGraph h).src e)) (τ ((g.toGraph h).dst e)) := by
  rw [← Equiv.sum_comp (I.vert.arrowCongr (Equiv.refl X))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Equiv.prod_comp I.edge]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  rcases I.ends j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; simp
  · rw [← h1, ← h2, hM]; simp

end SymPlGH.Evaluation.Ordinary.TypedRecord
