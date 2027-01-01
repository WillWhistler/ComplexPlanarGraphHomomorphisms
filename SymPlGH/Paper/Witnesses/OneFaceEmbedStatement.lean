module

public import SymPlGH.Paper.Witnesses.Defs
public import SymPlGH.Problem.Public.PublicBitPromise

/-!
# Connected components of a plane graph with genus-zero rotation systems

The statement of the embedding step of the one-face prefix sums (Section 48): a plane multigraph is split in
polynomial time into its connected components, and each component receives a genus-zero rotation
system.

* `componentRecords G`: one record per connected component of the plane input
  `G`, in the order of the component machine of `PlanarHom`: the list of its
  original vertices, its graph code on the local vertex numbers (the position
  in that list) with the original edges inside it in their original order, and
  the rotation row of every local vertex computed by the left-right planarity
  test, a dart being a pair of a local edge index and a side.
* `PlaneComponent`: a connected multigraph with a genus-zero rotation system,
  the part of a pinned plane input without face and pins.
* `ComponentSplit`: the claims. The records are computed in polynomial time;
  every record is the code and the rotation rows of a `PlaneComponent`; the
  vertex lists partition the vertices; an edge has both ends in one
  component or none; the local code lists exactly the edges inside.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open PlanarHom.Complexity (MixedCode FP)

/-! ### Raw records -/

/-- The graph code of a mixed occurrence code: the vertex count and the
endpoints of the binary occurrences, labels forgotten. -/
def mixedGraphCode (c : MixedCode) : GraphCode :=
  ⟨c.vertices, c.edges.map fun e => (e.1, e.2.1)⟩

/-- The rotation rows of a mixed code computed by the left-right planarity
test: the row of every vertex `0, …, n - 1`, a dart being the pair of an edge
index and a side. -/
def embedRows (c : MixedCode) : List (List (ℕ × Bool)) :=
  (List.range c.vertices).map fun v =>
    PlanarHom.PlanarityLRDirect.directRow c (PlanarHom.PlanarityLRConstraints.decideAligned c).2 v

/-- A raw component: the vertex count, the edge list, and the rotation row of
every vertex as darts `(edge, side)`. -/
abbrev RawComponent := ℕ × List (ℕ × ℕ) × List (List (ℕ × Bool))

/-- The record of one component of a plane input: its original vertices, in
the order of the local vertex numbers, and the raw component on the local
numbers. -/
abbrev ComponentRecord := List ℕ × RawComponent

/-- The graph code of a raw component. -/
def RawComponent.code (x : RawComponent) : GraphCode := ⟨x.1, x.2.1⟩

/-- The record of the vertex list `xs` of a component of the mixed code `m`. -/
def componentRecord (m : MixedCode) (xs : List ℕ) : ComponentRecord :=
  (xs, (xs.length, (mixedGraphCode (PlanarHom.GraphComponentCode.extract m xs)).edges,
    embedRows (PlanarHom.GraphComponentCode.extract m xs)))

/-- **The component records** of a plane input, one per connected component,
isolated vertices included. -/
def componentRecords (G : PlaneGraphInput) : List ComponentRecord :=
  (PlanarHom.GraphComponentCode.parts G.val.toPlanarHomMixedCode).map
    (componentRecord G.val.toPlanarHomMixedCode)

/-! ### Encodings -/

/-- Raw components in bits: the vertex count in unary, the edge list and the
rotation rows. Programs use its `toFinEncoding`. -/
abbrev rawComponentBits : PlanarHom.Complexity.BitEncoding RawComponent :=
  PlanarHom.Complexity.BitEncoding.unaryNat.prod
    ((PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat).list.prod
      (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.bool).list.list)

/-- Component records in bits. -/
abbrev componentRecordBits : PlanarHom.Complexity.BitEncoding ComponentRecord :=
  PlanarHom.Complexity.BitEncoding.nat.list.prod rawComponentBits

/-! ### Plane components -/

open PlanarHom.PlanarityLRRealization in
/-- **A plane component**: a connected multigraph with a genus-zero rotation
system (vertices plus faces equal edges plus two when there is an edge). -/
structure PlaneComponent where
  graph : GraphCode
  valid : graph.Valid
  rotation : RotationRows (codeGraph graph valid)
  connected : ∀ u v, (codeGraph graph valid).componentSetoid Finset.univ u v
  genusZero : 0 < graph.edges.length →
    graph.vertices + Fintype.card rotation.Face = graph.edges.length + 2

/-- The rotation rows of a plane component with darts as pairs of an edge
index and a side, as in the input word of a pinned plane input. -/
def PlaneComponent.rawRows (K : PlaneComponent) : List (List (ℕ × Bool)) :=
  (List.ofFn K.rotation.row).map (List.map fun a => (a.1.val, a.2))

/-- The raw component of a plane component. -/
def PlaneComponent.raw (K : PlaneComponent) : RawComponent :=
  (K.graph.vertices, K.graph.edges, K.rawRows)

open SymPlGH.GHStatement in
open scoped Classical in
/-- The value `Z_M` of a plane component: the sum over all colourings of the
product of one matrix entry per edge occurrence. -/
noncomputable def PlaneComponent.value {q : ℕ} (P : Presentation q) (K : PlaneComponent) :
    P.field.K :=
  ∑ σ : Fin K.graph.vertices → Fin q,
    ∏ e : Fin K.graph.edges.length,
      P.interaction.table (σ ((codeGraph K.graph K.valid).src e))
        (σ ((codeGraph K.graph K.valid).dst e))

/-! ### The claims -/

open SymPlGH.GHStatement in
/-- **Connected components with genus-zero rotations** (Section 48):
the component records of a plane input are computed in polynomial time from
its input word; they are the raw forms of plane components (connected, with a
genus-zero rotation system) whose values multiply to the value of the input;
the vertex list of a record has no repetition, lists original vertices, has
the length of the local vertex count, and the vertex lists together are a
permutation of all vertices; each edge has both ends in the vertex list of a
component or neither; the local edge list lists the edges with both ends in
the component, in their original order, at the local positions of their ends;
and so every product of one factor per edge occurrence, read on the original
vertex numbers, is the product over the components of the same products read
through the vertex lists. -/
structure ComponentSplit : Prop where
  polytime : FP SymPlGH.GHStatement.publicInputBits componentRecordBits.list componentRecords
  components : ∀ G : PlaneGraphInput, ∃ Ks : List PlaneComponent,
    Ks.map PlaneComponent.raw = (componentRecords G).map Prod.snd ∧
      ∀ (q : ℕ) (P : Presentation q), value P G = (Ks.map (PlaneComponent.value P)).prod
  nonempty : ∀ G : PlaneGraphInput, ∀ t ∈ componentRecords G, t.1 ≠ []
  nodup : ∀ G : PlaneGraphInput, ∀ t ∈ componentRecords G, t.1.Nodup
  lt : ∀ G : PlaneGraphInput, ∀ t ∈ componentRecords G, ∀ v ∈ t.1, v < G.val.vertices
  vertices : ∀ G : PlaneGraphInput, ∀ t ∈ componentRecords G, t.2.1 = t.1.length
  perm : ∀ G : PlaneGraphInput,
    ((componentRecords G).flatMap fun t => t.1).Perm (List.range G.val.vertices)
  closed : ∀ G : PlaneGraphInput, ∀ t ∈ componentRecords G, ∀ e ∈ G.val.edges,
    (e.1 ∈ t.1 ↔ e.2 ∈ t.1)
  edges : ∀ G : PlaneGraphInput, ∀ t ∈ componentRecords G,
    t.2.2.1 = (G.val.edges.filter fun e => decide (e.1 ∈ t.1 ∧ e.2 ∈ t.1)).map
      fun e => (t.1.idxOf e.1, t.1.idxOf e.2)
  edgeProduct : ∀ {M : Type} [CommMonoid M] (G : PlaneGraphInput) (w : ℕ → ℕ → M),
    (G.val.edges.map fun e => w e.1 e.2).prod =
      ((componentRecords G).map fun t =>
        (t.2.2.1.map fun e => w (t.1.getD e.1 0) (t.1.getD e.2 0)).prod).prod

end SymPlGH.Paper.Witnesses
