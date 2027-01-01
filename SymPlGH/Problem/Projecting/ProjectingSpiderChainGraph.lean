module

public import SymPlGH.Problem.Projecting.ProjectingTriangleGraph
public import SymPlGH.Problem.Projecting.ProjectingSpiderGlobal

/-!
# The abstract spider-chain graph

An ordered list of edge occurrences at each right vertex determines the
triangle chain.  The construction retains the left
vertices even when isolated, creates one internal vertex for a right
vertex of degree zero, and creates `k - 1` internal vertices for a
right vertex with `k ≥ 2` legs.  Its three edge occurrences per
triangle retain loops and parallel edges.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement

variable {L R E : Type} [Fintype R]

/-- Internal vertices belonging to a right vertex with an ordered leg list. -/
def chainInternalCount (legs : R → List E) (r : R) : ℕ :=
  if (legs r).length = 0 then 1 else (legs r).length - 1

/-- Original left vertices and the internal vertices of all chains. -/
abbrev ChainVertex (L : Type) {R E : Type} (legs : R → List E) :=
  L ⊕ (Σ r : R, Fin (chainInternalCount legs r))

/-- The `k - 1` triangles attached to a right vertex of degree `k`. -/
abbrev ChainTriangle {R E : Type} (legs : R → List E) :=
  Σ r : R, Fin ((legs r).length - 1)

/-- The `t`-th inner vertex of the spider chain at the right vertex `r`. -/
def chainInner (legs : R → List E)
    (r : R) (t : Fin ((legs r).length - 1)) :
    ChainVertex L legs :=
  Sum.inr ⟨r, ⟨t.val, by
    have hpos : 0 < (legs r).length := by
      have ht := t.isLt
      omega
    simp [chainInternalCount, Nat.ne_of_gt hpos, t.isLt]⟩⟩

/-- The first vertex of the `t`-th chain triangle: the left end of the `t`-th leg. -/
def chainFirst (I : Incidence L R E) (legs : R → List E)
    (r : R) (t : Fin ((legs r).length - 1)) :
    ChainVertex L legs :=
  Sum.inl (I.left ((legs r).get ⟨t.val, by
    have ht := t.isLt
    omega⟩))

/-- The second vertex of the `t`-th chain triangle: the next inner vertex, or the left end of the
    last leg. -/
def chainSecond (I : Incidence L R E) (legs : R → List E)
    (r : R) (t : Fin ((legs r).length - 1)) :
    ChainVertex L legs :=
  if hnext : t.val + 1 < (legs r).length - 1 then
    chainInner (L := L) legs r ⟨t.val + 1, hnext⟩
  else
    Sum.inl (I.left ((legs r).get ⟨t.val + 1, by
      have ht := t.isLt
      omega⟩))

/-- The internal vertex and two other corners of one physical triangle.
The edge from corner zero to one and the edge from two to zero carry
`H`; the edge from one to two carries `conj H`. -/
def chainCorner (I : Incidence L R E) (legs : R → List E)
    (t : ChainTriangle legs) : Fin 3 → ChainVertex L legs :=
  ![chainInner (L := L) legs t.1 t.2,
    chainFirst I legs t.1 t.2,
    chainSecond I legs t.1 t.2]

/-- The abstract graph underlying all the physical triangle chains. -/
def chainGraph (I : Incidence L R E) (legs : R → List E) :
    MultiGraph (ChainVertex L legs) (ChainTriangle legs × Fin 3) :=
  triangleGraph (chainCorner I legs)

/-- The chain graph is Eulerian even when leg endpoints are repeated. -/
theorem chainGraph_degree_even (I : Incidence L R E)
    (legs : R → List E) (v : ChainVertex L legs) :
    Even ((chainGraph I legs).degree v) :=
  triangleGraph_degree_even (chainCorner I legs) v

end SymPlGH.ProjectingSpider
