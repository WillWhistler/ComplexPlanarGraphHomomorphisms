module

public import SymPlGH.Problem.Binary.BinaryMixedHolantRosterEntry
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCheckedRawProductFP
/-!
# Port-order independence for symmetric mixed Boolean Holant

The current semantic graph contraction chooses an equivalence between
each finite incident-port fiber and a `Fin` arity. A symmetric signature
only reads the number of one-bits among those ports. This module states
that number using the graph's intrinsic two-ended edge roster, where a
loop contributes both ends and an isolate contributes zero.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement

/-- Number of incident one-labelled edge ends at a vertex. A loop is
counted twice, once at each end. -/
def binaryMixedHolantIncidentOneCount
    {V Edge : Type} [Fintype V] [Fintype Edge]
    (graph : MultiGraph V Edge) (assignment : Edge → Fin 2)
    (vertex : V) : ℕ :=
  Fintype.card
    {port : GraphVertexPort graph vertex //
      assignment (graphPortEdge port.val) = 1}

/-- The chosen numeric port equivalence preserves exactly the intrinsic
one-end count, including both occurrences at a loop. -/
theorem binaryMixedHolantIncidentOneCount_eq_binaryOneCount
    {V Edge : Type} [Fintype V] [Fintype Edge]
    (graph : MultiGraph V Edge) (assignment : Edge → Fin 2)
    (vertex : V) :
    binaryMixedHolantIncidentOneCount graph assignment vertex =
      binaryOneCount (fun port : Fin (graph.degree vertex) =>
        assignment (graphFactorEdgeAt graph vertex port)) := by
  classical
  unfold binaryMixedHolantIncidentOneCount binaryOneCount
  let equivalence := (graphVertexPortEquivDegree graph vertex).symm
  let fiberEquiv :
      {port : Fin (graph.degree vertex) //
        assignment (graphFactorEdgeAt graph vertex port) = 1} ≃
      {port : GraphVertexPort graph vertex //
        assignment (graphPortEdge port.val) = 1} :=
    Equiv.subtypeEquiv equivalence (by intro port; rfl)
  have hcard := Fintype.card_congr fiberEquiv
  rw [Fintype.card_subtype] at hcard
  exact hcard.symm

/-- Hamming weight is unchanged by a type-index cast. -/
theorem binaryOneCount_finCast {m n : ℕ}
    (h : m = n) (bits : Fin m → Fin 2) :
    binaryOneCount (fun j : Fin n => bits (Fin.cast h.symm j)) =
      binaryOneCount bits := by
  cases h
  rfl

/-- A symmetric roster evaluates each graph vertex by one canonical
Hamming-weight coordinate, independent of the chosen local port order. -/
theorem binaryMixedHolantValue_eq_incidentCoordinates
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hsymmetric : BinaryMixedHolantSymmetric E roster)
    (input : BinaryMixedHolantInput E roster) :
    let graph := input.val.1.val.toGraph
      (Classical.choose input.val.1.property)
    binaryMixedHolantValue E roster input =
      ∑ assignment : Fin input.val.1.val.edges.length → Fin 2,
        ∏ vertex : Fin input.val.1.val.vertices,
          binarySignatureCoordinate
            (binaryMixedHolantSignatureAt E roster input vertex)
            (binaryMixedHolantIncidentOneCount graph assignment vertex) := by
  classical
  dsimp only
  unfold binaryMixedHolantValue
  dsimp only
  apply Finset.sum_congr rfl
  intro assignment _
  apply Finset.prod_congr rfl
  intro vertex _
  let signature := binaryMixedHolantSignatureAt E roster input vertex
  let bits : Fin signature.arity → Fin 2 := fun port =>
    assignment (graphFactorEdgeAt
      (input.val.1.val.toGraph (Classical.choose input.val.1.property))
      vertex
      (Fin.cast (binaryMixedHolantSignatureAt_arity E roster input vertex).symm port))
  have hsym : IsBinarySymmetric signature :=
    hsymmetric (Classical.choose (input.property.2 vertex))
  have hcount : binaryMixedHolantIncidentOneCount
      (input.val.1.val.toGraph (Classical.choose input.val.1.property))
      assignment vertex = binaryOneCount bits := by
    rw [binaryMixedHolantIncidentOneCount_eq_binaryOneCount]
    exact (binaryOneCount_finCast
      (binaryMixedHolantSignatureAt_arity E roster input vertex)
      (fun port => assignment (graphFactorEdgeAt
        (input.val.1.val.toGraph (Classical.choose input.val.1.property))
        vertex port))).symm
  rw [hcount]
  exact hsym bits (binaryCanonicalAssignment signature.arity
    (binaryOneCount bits)) (by
      exact (binaryOneCount_canonical signature.arity
        (binaryOneCount bits) (binaryOneCount_le_arity bits)).symm)

end SymPlGH.GHStatement
