module

public import PlanarHom.PlanarEmbedding

/-!
# Plane drawing of an edgeless finite multigraph

Every finite vertex set has a distinct placement on the horizontal axis.
The empty edge type supplies all curve conditions vacuously.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

noncomputable section

/-- A finite edgeless multigraph has a literal plane drawing, including
the empty graph and graphs with isolated vertices. -/
def edgelessDrawing {V E : Type*} [Finite V] [IsEmpty E]
    (G : MultiGraph V E) : PlaneDrawing G := by
  letI : Fintype V := Fintype.ofFinite V
  let label := Fintype.equivFin V
  refine
    { point := fun v => (((label v).val : ℝ), 0)
      point_injective := ?_
      curve := fun e => isEmptyElim e
      curve_zero := fun e => isEmptyElim e
      curve_one := fun e => isEmptyElim e
      interior_injective := fun e => isEmptyElim e
      interior_avoids := fun e => isEmptyElim e }
  intro u v h
  have hn : (label u).val = (label v).val :=
    Nat.cast_injective (congrArg Prod.fst h)
  exact label.injective (Fin.ext hn)

theorem planar_of_isEmpty_edges {V E : Type*} [Finite V] [IsEmpty E]
    (G : MultiGraph V E) : G.Planar :=
  ⟨edgelessDrawing G⟩

end
end PlanarHom.MultiGraph
