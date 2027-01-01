module

public import SymPlGH.Paper.Census.Interfaces

/-!
# Statements used by the assembly of the census

* `IsoCode g h`: the codes are valid and their multigraphs are isomorphic.
* `IsoCodeEquivalenceStatement`: `IsoCode` is symmetric and transitive.
* `IsoTransportStatement`: an operation on one of two isomorphic codes is matched by an operation
  on the other, with isomorphic results (a loop or a pendant edge at the image vertex, a parallel
  edge or a subdivision at the image edge occurrence).
* `IsoInvariantsStatement`: isomorphic codes have the same number of edge occurrences, and are
  plane, connected, cores together.
* `IsoParitiesStatement`, `IsoValueStatement`: the two parities and the value of `C₈` are
  invariants of isomorphism (for multigraphs on arbitrary finite types).
* `opsOf g`: the operations that fit a code, in a fixed order (`mem_opsOf_iff`).
* `addEdge`, `SimpleStepCert`: one step of the enumeration of simple graphs on a fixed set of
  vertices, an edge added between two vertices that are not adjacent.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight SymPlGH.Paper.Example
open SymPlGH.Paper.Census.GraphCode

/-- Two valid codes with isomorphic multigraphs. -/
def IsoCode (g h : GraphCode) : Prop :=
  ∃ (hg : g.Valid) (hh : h.Valid), MultiGraph.Iso (g.toGraph hg) (h.toGraph hh)

def IsoCodeEquivalenceStatement : Prop :=
  (∀ g h, IsoCode g h → IsoCode h g) ∧ ∀ g h k, IsoCode g h → IsoCode h k → IsoCode g k

/-- **Operations along an isomorphism.** -/
def IsoTransportStatement : Prop :=
  ∀ (g h : GraphCode) (o : Op), IsoCode g h → o.Fits g →
    ∃ o' : Op, o'.Fits h ∧ IsoCode (apply g o) (apply h o')

def IsoInvariantsStatement : Prop :=
  ∀ g h, IsoCode g h → g.edges.length = h.edges.length ∧ (PlaneCode g ↔ PlaneCode h) ∧
    (Connected g ↔ Connected h) ∧ (IsCore g ↔ IsCore h)

/-- **The two parities are invariants of isomorphism.** -/
def IsoParitiesStatement : Prop :=
  ∀ {V E W F : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [DecidableEq W]
    [Fintype F] (G : MultiGraph V E) (H : MultiGraph W F), MultiGraph.Iso G H →
    (FourCutsEvenAt G ↔ FourCutsEvenAt H) ∧ (ThreeCutsDivisibleAt G ↔ ThreeCutsDivisibleAt H)

/-- **The value of `C₈` is an invariant of isomorphism.** -/
def IsoValueStatement : Prop :=
  ∀ {V E W F : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [DecidableEq W]
    [Fintype F] (G : MultiGraph V E) (H : MultiGraph W F), MultiGraph.Iso G H →
    partitionFunction G orderEight = partitionFunction H orderEight

/-- The operations that fit a code: loops, then pendant edges, at each vertex; parallel edges,
then subdivisions, at each edge occurrence. -/
def opsOf (g : GraphCode) : List Op :=
  (List.range g.vertices).map Op.loop ++ (List.range g.vertices).map Op.pendant ++
    (List.range g.edges.length).map Op.parallel ++ (List.range g.edges.length).map Op.subdivide

theorem mem_opsOf_iff (g : GraphCode) (o : Op) : o ∈ opsOf g ↔ o.Fits g := by
  cases o <;> simp [opsOf, Op.Fits]

/-- An edge between `u` and `w`. -/
def addEdge (g : GraphCode) (u w : ℕ) : GraphCode := ⟨g.vertices, g.edges ++ [(u, w)]⟩

/-- **One step of the enumeration of simple graphs**: the edge `u w` added to the
representative `src` of the previous level is isomorphic, by the vertex map `perm`, to the
representative `dst` of this level. -/
structure SimpleStepCert where
  src : ℕ
  u : ℕ
  w : ℕ
  dst : ℕ
  perm : List ℕ
  deriving Repr

def SimpleStepCert.check (prev cur : List GraphCode) (c : SimpleStepCert) : Bool :=
  match prev[c.src]?, cur[c.dst]? with
  | some g, some h => isoCheck (addEdge g c.u c.w) h c.perm
  | _, _ => false

end SymPlGH.Paper.Census
