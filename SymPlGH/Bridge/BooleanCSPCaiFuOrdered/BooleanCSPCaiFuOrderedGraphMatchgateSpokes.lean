module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuH2MChartClass
public import SymPlGH.Core.GaussianBorderedVacuum

/-!
# Ordered open matching signatures and a planar spoke family

Cai–Gorenstein, *Matchgates Revisited*, arXiv:1303.6729, §2,
defines a planar graph with external nodes on the outer face in
clockwise order. Bit one deletes its external node and incident
edges; the resulting table entry is the weighted perfect-matching
sum. `OrderedOpenWeightedGraph.signature` records exactly this
ordered deletion and matching convention, but its graph record has
no embedding or outer-face certificate.

The spoke graph has one private internal neighbor for each ordered
external node. It is the smallest weighted family of graph matching
signatures with arbitrary arity; its chart construction is below.

The checked result here handles this spoke family only. The general
published `M` class needs an ordered, planar graph-signature-to-chart
proof (including boundary Pfaffian signs), or a separate MGI-to-chart
representation theorem. The fixed-language theorem below requires
literal equality of each inverse-Hadamard transformed symbol to a
spoke signature; no theorem in this file derives that premise from
arbitrary graph-matchgate realizability.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open scoped Classical BigOperators

/-- A finite weighted graph with `n` distinctly ordered external
vertices and `m` internal vertices. Edge indices distinguish parallel
edges. This record does not assert an outer-face embedding. -/
structure OrderedOpenWeightedGraph (K : Type*)
    (n m e : ℕ) where
  source : Fin e → Fin n ⊕ Fin m
  target : Fin e → Fin n ⊕ Fin m
  distinct : ∀ edge, source edge ≠ target edge
  weight : Fin e → K

namespace OrderedOpenWeightedGraph

variable {K : Type*} [Field K] {n m e : ℕ}
  (graph : OrderedOpenWeightedGraph K n m e)

/-- A one-bit external assignment removes exactly the external
vertices carrying one; internal vertices are never removed. -/
def active (_graph : OrderedOpenWeightedGraph K n m e)
    (assignment : Fin n → Fin 2) :
    Fin n ⊕ Fin m → Prop
  | .inl port => assignment port = 0
  | .inr _ => True

/-- A selected labelled edge set covers each remaining vertex once
and uses no edge incident to a deleted external vertex. -/
def IsPerfectMatching (assignment : Fin n → Fin 2)
    (selected : Finset (Fin e)) : Prop :=
  (∀ edge ∈ selected,
    graph.active assignment (graph.source edge) ∧
    graph.active assignment (graph.target edge)) ∧
  ∀ vertex, graph.active assignment vertex →
    (selected.filter (fun edge =>
      graph.source edge = vertex ∨
      graph.target edge = vertex)).card = 1

/-- Cai–Gorenstein's weighted perfect-matching polynomial on the
induced graph after the ordered external removals. -/
noncomputable def signature (assignment : Fin n → Fin 2) : K :=
  ∑ selected ∈ (Finset.univ.filter
      (graph.IsPerfectMatching assignment)),
    ∏ edge ∈ selected, graph.weight edge

end OrderedOpenWeightedGraph

end SymPlGH.Bridge
