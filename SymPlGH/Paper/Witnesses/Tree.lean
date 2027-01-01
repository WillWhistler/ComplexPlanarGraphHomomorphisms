module

public import PlanarHom.PottsRandomCluster

/-!
# Pinned values on a tree

The last stage of the one-face argument (Section 48): once the dual
tree is used up the remaining connected graph is a tree, and its value with
pins is computed from the leaves, multiplying child messages and the pin
indicator at each vertex and summing against the edge to the parent.

Pins are vertex weights: a weight `w v` on the colours at every vertex, the
indicator of the prescribed colour at a pinned vertex and `1` elsewhere. This
file defines the weighted value and states the leaf step: removing a leaf `v`
with its edge to `u` multiplies the weight at `u` by the message
`c ↦ ∑ₓ M c x * w v x`.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarHom

/-- The value of a multigraph with vertex weights `w`: the sum over the
colourings of the product of the vertex weights and of one matrix entry per
edge occurrence. -/
def vertexWeightedSum {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing K] {q : ℕ}
    (G : PlanarHom.MultiGraph V E) (M : Fin q → Fin q → K) (w : V → Fin q → K) : K :=
  ∑ σ : V → Fin q, (∏ v, w v (σ v)) * ∏ e, M (σ (G.src e)) (σ (G.dst e))

/-- The graph with the leaf `v` and its edge `e` removed, when no other edge
meets `v`. -/
def peelLeaf {V E : Type*} (G : PlanarHom.MultiGraph V E) (v : V) (e : E)
    (hv : ∀ f, f ≠ e → G.src f ≠ v ∧ G.dst f ≠ v) :
    PlanarHom.MultiGraph {x : V // x ≠ v} {f : E // f ≠ e} where
  src f := ⟨G.src f.1, (hv f.1 f.2).1⟩
  dst f := ⟨G.dst f.1, (hv f.1 f.2).2⟩

/-- The weights after removing the leaf `v` attached to `u`: the weight at `u`
is multiplied by the message of `v`. -/
def peelWeights {V K : Type*} [DecidableEq V] [CommRing K] {q : ℕ} (M : Fin q → Fin q → K)
    (w : V → Fin q → K) (v u : V) : {x : V // x ≠ v} → Fin q → K :=
  fun x c => if x.1 = u then w u c * ∑ y, M c y * w v y else w x.1 c

/-- **The leaf step** (Section 48). For a symmetric matrix, a vertex
`v ≠ u` met only by the edge `e` joining it to `u` can be removed, with its
message multiplied into the weight at `u`, without changing the value. -/
def LeafStep : Prop :=
  ∀ {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing K] {q : ℕ}
    (G : PlanarHom.MultiGraph V E) (M : Fin q → Fin q → K) (w : V → Fin q → K) (v u : V) (e : E)
    (hv : ∀ f, f ≠ e → G.src f ≠ v ∧ G.dst f ≠ v),
    u ≠ v → ((G.src e = v ∧ G.dst e = u) ∨ (G.src e = u ∧ G.dst e = v)) →
    (∀ a b, M a b = M b a) →
    vertexWeightedSum G M w = vertexWeightedSum (peelLeaf G v e hv) M (peelWeights M w v u)

/-- **Trees have leaves.** A connected multigraph with at least two vertices
and one edge fewer than vertices has a vertex `v` met by a single edge, which
joins it to another vertex. -/
def TreeHasLeaf : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph V E),
    (∀ u v, G.componentSetoid Finset.univ u v) → 2 ≤ Fintype.card V →
    Fintype.card E + 1 = Fintype.card V →
    ∃ (v u : V) (e : E), u ≠ v ∧ ((G.src e = v ∧ G.dst e = u) ∨ (G.src e = u ∧ G.dst e = v)) ∧
      ∀ f, f ≠ e → G.src f ≠ v ∧ G.dst f ≠ v

end SymPlGH.Paper.Witnesses
