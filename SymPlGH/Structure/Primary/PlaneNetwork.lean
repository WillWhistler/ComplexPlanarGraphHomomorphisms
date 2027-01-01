module

public import SymPlGH.Bridge.RotationContourEulerSystem
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge
public import SymPlGH.Problem.TwoSorted.TwoSortedEffectiveProduct
public import SymPlGH.Problem.AdjacentPairGraph

/-!
# Plane networks of a two-sorted palette given by rotation rows

See Section 10. The plane constructions of Lemma 10.3 (the corner links around
the old vertices) are combinatorial operations on rotation rows. This file fixes the
combinatorial form of a network of the palette and the plane statement that turns
such a network into an actual gadget.

* `apexGraph src dst`: the edges `src, dst : E → Fin n ⊕ V` together with one apex
  vertex `none` joined to every port by one designated edge.
* `PlaneNetwork P n`: the data of a network: edges between ports and private vertices,
  a side for every vertex, an edge kind for every edge and mark words at the private
  vertices.
* `PlaneNetwork.Rows N`: rotation rows of the apex graph of `N` with Euler measure zero
  and apex row listing the designated edges in port order, so the ports lie in this
  order on one face of the network.
* `PlaneNetwork.SublistRows N`: rotation rows of any graph with an apex whose edges
  without an end at the apex are the edges of `N`, with Euler measure zero and the
  designated port darts forming a sublist of a rotation of the apex row.
  - `.direct p`: from a row to a column, table `K^{∘p}` (`p` parallel edges);
  - `.path α β`: between two vertices of one side, through a middle vertex of the
    other side, table `Σ_z K(u,z)^α K(w,z)^β`.
* `PlaneNetwork.tensor`: the boundary tensor at port colours, zero at colours of the
  wrong shore, as `ResidueBoundaryGadget.tensor`.
* `PlaneNetwork.Legal`: the residue law of the palette at every private vertex, the
  exponents counted as degrees, and at every middle vertex of a path.
* `PlaneNetworkGadgets R`, `SublistNetworkGadgets R`: every legal network with either
  certificate is, up to a nonzero scalar, the tensor of an actual gadget of `R` with
  unmarked ports (proved in `SymPlGH.Structure.Primary.PlaneNetworkValue`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open scoped Classical BigOperators

variable {l r : ℕ}

/-- The network edges with one apex `none` joined to each port by the edge `.inl i`. -/
def apexGraph {n : ℕ} {V E : Type} (src dst : E → Fin n ⊕ V) :
    MultiGraph (Option (Fin n ⊕ V)) (Fin n ⊕ E) where
  src := Sum.elim (fun _ => none) (fun e => some (src e))
  dst := Sum.elim (fun i => some (.inl i)) (fun e => some (dst e))

/-- The network edges without the apex. -/
def baseGraph {n : ℕ} {V E : Type} (src dst : E → Fin n ⊕ V) : MultiGraph (Fin n ⊕ V) E where
  src := src
  dst := dst

/-- How a network edge is realized in the palette. -/
inductive EdgeKind where
  /-- `p` parallel edges from a row to a column. -/
  | direct (p : ℕ)
  /-- A middle vertex of the other side, joined by `α` edges to the source and `β` edges
  to the target. -/
  | path (α β : ℕ)

/-- The exponents of an edge kind at its source and at its target. -/
def EdgeKind.ends : EdgeKind → ℕ × ℕ
  | .direct p => (p, p)
  | .path α β => (α, β)

/-- A two-sorted network over the presentation `P` with `n` ordered ports
(for Lemma 10.4). -/
structure PlaneNetwork (P : Presentation l r) (n : ℕ) where
  V : Type
  E : Type
  [finV : Fintype V]
  [finE : Fintype E]
  [decE : DecidableEq E]
  src : E → Fin n ⊕ V
  dst : E → Fin n ⊕ V
  side : Fin n ⊕ V → Bool
  kind : E → EdgeKind
  kindSides : ∀ e, match kind e with
    | .direct _ => side (src e) = false ∧ side (dst e) = true
    | .path _ _ => side (src e) = side (dst e)
  marks : (v : V) → List (ShoreMark P (side (.inr v)))

namespace PlaneNetwork

variable {P : Presentation l r} {n : ℕ} (N : PlaneNetwork P n)

attribute [instance] PlaneNetwork.finV PlaneNetwork.finE PlaneNetwork.decE

/-- Plane rows of the apex graph of the network with the ports in order on the apex. -/
structure Rows where
  rows : RotationRows (apexGraph N.src N.dst)
  plane : (SymPlGH.Bridge.RotationContour.rotationSystem rows).planarEulerMeasure = 0
  apexRow : rows.row none = List.ofFn (fun i => ((Sum.inl i : Fin n ⊕ N.E), true))

/-- Plane rows of a graph with an apex whose edges away from the apex are the edges of the
network, with the designated port darts in order as a sublist of a rotation of the apex
row. -/
structure SublistRows where
  A : Type
  [finA : Fintype A]
  [decA : DecidableEq A]
  graph : MultiGraph (Option (Fin n ⊕ N.V)) A
  rows : RotationRows graph
  plane : (SymPlGH.Bridge.RotationContour.rotationSystem rows).planarEulerMeasure = 0
  outerEdge : Fin n → A
  shift : ℕ
  sub : (List.ofFn fun i => (outerEdge i, true)).Sublist ((rows.row none).rotate shift)
  outer_dst : ∀ i, graph.dst (outerEdge i) = some (.inl i)
  inner : N.E ≃ {e : A // graph.src e ≠ none ∧ graph.dst e ≠ none}
  innerSrc : ∀ e, graph.src (inner e).val = some (N.src e)
  innerDst : ∀ e, graph.dst (inner e).val = some (N.dst e)

/-- The block read on two colours; zero unless the first is a row colour and the second a
column colour. -/
def edgeTable (P : Presentation l r) (x y : Fin l ⊕ Fin r) : P.field.K :=
  match x, y with
  | .inl a, .inr b => P.block a b
  | _, _ => 0

/-- The table of an edge kind at the colours of its two ends. A path between rows sums
over a middle column, a path between columns over a middle row. -/
def kindTable (P : Presentation l r) : EdgeKind → Bool → Fin l ⊕ Fin r → Fin l ⊕ Fin r → P.field.K
  | .direct p, _, x, y => edgeTable P x y ^ p
  | .path α β, false, x, y => ∑ b : Fin r, edgeTable P x (.inr b) ^ α * edgeTable P y (.inr b) ^ β
  | .path α β, true, x, y => ∑ a : Fin l, edgeTable P (.inl a) x ^ α * edgeTable P (.inl a) y ^ β

/-- The product of the fields of a mark word of either side at a colour. -/
def markValue (P : Presentation l r) : (s : Bool) → List (ShoreMark P s) → Fin l ⊕ Fin r → P.field.K
  | false, word, .inl a => (word.map fun m => P.leftFields.get m a).prod
  | true, word, .inr b => (word.map fun m => P.rightFields.get m b).prod
  | _, _, _ => 0

/-- The grade sum of a mark word of either side. -/
def markGrade {P : Presentation l r} (R : ResiduePalette P) : (s : Bool) → List (ShoreMark P s) → ℕ
  | false, word => (word.map R.left_grade).sum
  | true, word => (word.map R.right_grade).sum

/-- The boundary tensor of the network at a colouring of the ports, extended by zero at
colourings of the wrong shores, as `ResidueBoundaryGadget.tensor`. -/
def tensor (x : Fin n → Fin l ⊕ Fin r) : P.field.K :=
  if ∀ i, shoreSide (x i) = N.side (.inl i) then
    ∑ c : N.V → Fin l ⊕ Fin r,
      (∏ v : N.V, if shoreSide (c v) = N.side (.inr v) then (1 : P.field.K) else 0) *
      (∏ e : N.E, kindTable P (N.kind e) (N.side (N.src e))
        (Sum.elim x c (N.src e)) (Sum.elim x c (N.dst e))) *
      ∏ v : N.V, markValue P (N.side (.inr v)) (N.marks v) (c v)
  else 0

/-- The degree of a vertex with the exponents of the edge kinds counted. -/
def weightedDegree (u : Fin n ⊕ N.V) : ℕ :=
  ∑ e : N.E, ((if N.src e = u then (N.kind e).ends.1 else 0) +
    (if N.dst e = u then (N.kind e).ends.2 else 0))

/-- The residue law of the palette: at every private vertex the grades of its marks sum to
its weighted degree modulo the order of its shore, and at the middle vertex of every path
the two exponents sum to zero modulo the order of the other shore. -/
def Legal (R : ResiduePalette P) : Prop :=
  (∀ v : N.V, markGrade R (N.side (.inr v)) (N.marks v) % R.shoreOrder (N.side (.inr v)) =
    N.weightedDegree (.inr v) % R.shoreOrder (N.side (.inr v))) ∧
  ∀ e : N.E, ∀ α β : ℕ, N.kind e = .path α β →
    (α + β) % R.shoreOrder (!N.side (N.src e)) = 0

end PlaneNetwork

/-- Legal networks with sublist rows are gadgets. -/
def SublistNetworkGadgets {P : Presentation l r} (R : ResiduePalette P) : Prop :=
  ∀ {n : ℕ} (N : PlaneNetwork P n), Nonempty N.SublistRows → N.Legal R →
    ∃ (G : ResidueBoundaryGadget R (fun i => N.side (.inl i))) (c : P.field.K),
      c ≠ 0 ∧ G.UnmarkedTerminals ∧ G.tensor = c • N.tensor

end SymPlGH.Structure.Primary
