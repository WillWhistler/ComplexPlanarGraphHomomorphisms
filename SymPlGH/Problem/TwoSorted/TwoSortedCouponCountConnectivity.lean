module

public import SymPlGH.Problem.TwoSorted.TwoSortedCouponCountQuery
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphWalkConnectivity

/-! Copying each labelled edge at least once preserves endpoint connectivity. -/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.Algorithm.Pfaffian

/-- A positively replicated support edge still gives an endpoint step,
using its physical copy at index zero. -/
theorem GraphCode.endpointStep_replicateEdgeOccurrences
    (g : GraphCode) (valid : g.Valid) (count : Fin g.edges.length → ℕ)
    (positive : ∀ edge, 0 < count edge)
    {x y : Fin g.leftVertices ⊕ Fin g.rightVertices}
    (hxy : EndpointStep (g.toGraph valid).src (g.toGraph valid).dst x y) :
    let copies := (g.replicateEdgeOccurrences count).toGraph
      (g.replicateEdgeOccurrences_valid valid count)
    EndpointStep copies.src copies.dst x y := by
  obtain ⟨edge, hsource, htarget⟩ := hxy
  let copy := g.replicatedEdgeEquiv count ⟨edge, ⟨0, positive edge⟩⟩
  have hcopy : (g.replicateEdgeOccurrences count).edges.get copy = g.edges.get edge :=
    g.get_replicatedEdgeEquiv count _
  let replicated := (g.replicateEdgeOccurrences count).toGraph
    (g.replicateEdgeOccurrences_valid valid count)
  change EndpointStep replicated.src replicated.dst x y
  have hs : replicated.src copy = (g.toGraph valid).src edge := by
    apply congrArg Sum.inl
    exact Fin.ext (congrArg Prod.fst hcopy)
  have ht : replicated.dst copy = (g.toGraph valid).dst edge := by
    apply congrArg Sum.inr
    exact Fin.ext (congrArg Prod.snd hcopy)
  exact ⟨copy, hs.trans hsource, ht.trans htarget⟩

/-- Positive copy counts preserve every connection to the chosen root. -/
theorem GraphCode.eqvGen_replicateEdgeOccurrences
    (g : GraphCode) (valid : g.Valid) (count : Fin g.edges.length → ℕ)
    (positive : ∀ edge, 0 < count edge)
    {x y : Fin g.leftVertices ⊕ Fin g.rightVertices}
    (hxy : Relation.EqvGen (EndpointStep (g.toGraph valid).src (g.toGraph valid).dst) x y) :
    let copies := (g.replicateEdgeOccurrences count).toGraph
      (g.replicateEdgeOccurrences_valid valid count)
    Relation.EqvGen (EndpointStep copies.src copies.dst) x y := by
  dsimp only
  induction hxy with
  | rel x y hstep => exact .rel x y (g.endpointStep_replicateEdgeOccurrences valid count positive hstep)
  | refl x => exact .refl x
  | symm x y _ ih => exact .symm x y ih
  | trans x y z _ _ h₁ h₂ => exact .trans x y z h₁ h₂

end SymPlGH.TwoSorted
