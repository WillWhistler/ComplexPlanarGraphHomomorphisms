module

public import SymPlGH.Paper.Census.AssemblyInterfaces

/-!
# Statements for the enumeration of simple graphs

The cores of Section 50.4 are simple graphs on at most eight vertices. They are found among all
simple graphs on `V` vertices with `e` edges, enumerated by adding one edge at a time.

* `SimpleCode g`: no loop and no two parallel edge occurrences.
* `AddEdgeTransportStatement`: an edge added between two vertices that are not joined, on one
  of two isomorphic codes, is matched by an edge added on the other, between two vertices
  `u' < w'` that are not joined, with isomorphic results.
* `DegreeBoundStatement`: a valid code with every degree at least three has at most two thirds of
  its edge occurrences as vertices.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- No loop and no two parallel edge occurrences. -/
def SimpleCode (g : GraphCode) : Prop :=
  (∀ p ∈ g.edges, p.1 ≠ p.2) ∧ (g.edges.map fun p => (min p.1 p.2, max p.1 p.2)).Nodup

/-- The vertices `u`, `w` of the code are joined by an edge occurrence. -/
def Joined (g : GraphCode) (u w : ℕ) : Prop := (u, w) ∈ g.edges ∨ (w, u) ∈ g.edges

/-- **Added edges along an isomorphism.** -/
def AddEdgeTransportStatement : Prop :=
  ∀ (g h : GraphCode) (u w : ℕ), IsoCode g h → u < g.vertices →
    w < g.vertices → u ≠ w → ¬ Joined g u w →
    ∃ u' w', u' < w' ∧ w' < h.vertices ∧ ¬ Joined h u' w' ∧
      IsoCode (addEdge g u w) (addEdge h u' w')

/-- **Few vertices**: `3 V ≤ 2 E` when every degree is at least three. -/
def DegreeBoundStatement : Prop :=
  ∀ g : GraphCode, g.Valid → IsCore g → 3 * g.vertices ≤ 2 * g.edges.length

end SymPlGH.Paper.Census
