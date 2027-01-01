module

public import SymPlGH.Paper.Example.Defs

/-!
# The planar parity lemma: statement

Give each vertex of a plane bipartite multigraph a label in `𝔽₂²`. Suppose that
at every vertex of nonzero label the labels of its neighbours, counted with
edge multiplicity, sum to zero. Then for any nonzero label `α` on the left shore
and any nonzero label `β` on the right shore, the number of edges joining a left
vertex labelled `α` to a right vertex labelled `β` is even (Lemma 15.2).

The left shore is the shore `false` of a proper shore assignment.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement

variable {V E : Type}

/-- The sum of the labels of the neighbours of `v`, one term for each endpoint
incidence of an edge occurrence at `v`: an edge from `v` to `w` contributes the
label of `w`. -/
def neighbourSum [Fintype E] [DecidableEq V] (G : MultiGraph V E) (ℓ : V → ZMod 2 × ZMod 2)
    (v : V) :
    ZMod 2 × ZMod 2 :=
  (∑ e, if G.src e = v then ℓ (G.dst e) else 0) +
    ∑ e, if G.dst e = v then ℓ (G.src e) else 0

/-- The edge occurrence `e` joins a left vertex labelled `α` to a right vertex
labelled `β`; the left shore is `side = false`. -/
def JoinsLabels (G : MultiGraph V E) (side : V → Bool) (ℓ : V → ZMod 2 × ZMod 2)
    (α β : ZMod 2 × ZMod 2) (e : E) : Prop :=
  (side (G.src e) = false ∧ ℓ (G.src e) = α ∧ ℓ (G.dst e) = β) ∨
    (side (G.dst e) = false ∧ ℓ (G.dst e) = α ∧ ℓ (G.src e) = β)

open Classical in
/-- The number of edge occurrences joining a left vertex labelled `α` to a right
vertex labelled `β`. -/
noncomputable def labelEdgeCount [Fintype E] (G : MultiGraph V E) (side : V → Bool)
    (ℓ : V → ZMod 2 × ZMod 2) (α β : ZMod 2 × ZMod 2) : ℕ :=
  (Finset.univ.filter fun e => JoinsLabels G side ℓ α β e).card

/-- **The planar parity lemma.** In a plane bipartite multigraph whose vertices
carry labels in `𝔽₂²`, such that at every vertex of nonzero label the
neighbouring labels sum to zero, the number of edges between left vertices of
any given nonzero label and right vertices of any given nonzero label is
even. -/
def PlanarParity : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
    G.IsPlane → ∀ side : V → Bool, G.ProperSide side →
      ∀ ℓ : V → ZMod 2 × ZMod 2, (∀ v, ℓ v ≠ 0 → neighbourSum G ℓ v = 0) →
        ∀ α β : ZMod 2 × ZMod 2, α ≠ 0 → β ≠ 0 → Even (labelEdgeCount G side ℓ α β)

end SymPlGH.Paper.RealHadamard
