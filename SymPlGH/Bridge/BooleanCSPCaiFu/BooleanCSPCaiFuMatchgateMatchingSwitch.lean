module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchingOverlayPartner
public import SymPlGH.Algorithm.Pfaffian.MatchgateBoundaryPairParity

/-!
# The involution on matching pairs in an ordered identity

The marked index changes to the other end of its overlay component.
The union of the two matchings keeps the same physical adjacencies,
so the next switch takes the same component back to the initial term.
-/

@[expose] public section

namespace SymPlGH.Bridge.OrderedOpenWeightedGraph

open SymPlGH.Algorithm.Pfaffian SymPlGH.GHStatement
open scoped Classical BigOperators

noncomputable section

variable {K : Type*} {n m e : ℕ} (graph : OrderedOpenWeightedGraph K n m e)

/-- Each term contains its marked differing port and two perfect
matching selections at the corresponding toggled words. -/
def matchgateIdentityMatchingTerms (left right : Fin n → Fin 2) :
    Finset (Fin n × Finset (Fin e) × Finset (Fin e)) :=
  Finset.univ.filter fun term =>
    left term.1 ≠ right term.1 ∧
      graph.IsPerfectMatching (binaryToggleAt left term.1) term.2.1 ∧
      graph.IsPerfectMatching (binaryToggleAt right term.1) term.2.2

abbrev MatchgateTerm (left right : Fin n → Fin 2) := ↥(graph.matchgateIdentityMatchingTerms left right)

variable {left right : Fin n → Fin 2}

theorem termDifferent (term : graph.MatchgateTerm left right) :
    left term.val.1 ≠ right term.val.1 :=
  (Finset.mem_filter.mp term.property).2.1

theorem termPerfectFirst (term : graph.MatchgateTerm left right) :
    graph.IsPerfectMatching (binaryToggleAt left term.val.1) term.val.2.1 :=
  (Finset.mem_filter.mp term.property).2.2.1

theorem termPerfectSecond (term : graph.MatchgateTerm left right) :
    graph.IsPerfectMatching (binaryToggleAt right term.val.1) term.val.2.2 :=
  (Finset.mem_filter.mp term.property).2.2.2

def termRoot (term : graph.MatchgateTerm left right) :
    ↥(matchingDifferencePorts (binaryToggleAt left term.val.1) (binaryToggleAt right term.val.1)) :=
  ⟨term.val.1, (mem_matchingDifferencePorts_toggle_iff left right term.val.1 term.val.1).mpr
    (graph.termDifferent term)⟩

def termPartner (term : graph.MatchgateTerm left right) :
    ↥(matchingDifferencePorts (binaryToggleAt left term.val.1) (binaryToggleAt right term.val.1)) :=
  graph.matchingOverlayPartner (graph.termPerfectFirst term) (graph.termPerfectSecond term) (graph.termRoot term)

def termComponent (term : graph.MatchgateTerm left right) : Set (Fin n ⊕ Fin m) :=
  graph.matchingOverlayPortComponent term.val.2.1 term.val.2.2 term.val.1

def matchgateIdentitySwitch (term : graph.MatchgateTerm left right) : graph.MatchgateTerm left right := by
  let partner := graph.termPartner term
  let component := graph.termComponent term
  refine ⟨(partner.val, graph.switchMatchingComponent component term.val.2.1 term.val.2.2,
    graph.switchMatchingComponent component term.val.2.2 term.val.2.1), ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · exact (mem_matchingDifferencePorts_toggle_iff left right term.val.1 partner.val).mp partner.property
  · exact graph.switchMatchingComponent_atPartner left right term.val.2.1 term.val.2.2 term.val.1
      (graph.termDifferent term) (graph.termPerfectFirst term) (graph.termPerfectSecond term)

private theorem termPartner_ne (term : graph.MatchgateTerm left right) :
    (graph.termPartner term).val ≠ term.val.1 :=
  graph.matchingOverlayPartner_ne (graph.termPerfectFirst term) (graph.termPerfectSecond term) (graph.termRoot term)

theorem matchgateIdentitySwitch_ne (term : graph.MatchgateTerm left right) :
    graph.matchgateIdentitySwitch term ≠ term := by
  intro equal
  exact graph.termPartner_ne term (congrArg (fun t : graph.MatchgateTerm left right => t.val.1) equal)

theorem matchgateIdentitySwitch_involutive :
    Function.Involutive (fun term : graph.MatchgateTerm left right => graph.matchgateIdentitySwitch term) := by
  intro term
  let switched := graph.matchgateIdentitySwitch term
  let component := graph.termComponent term
  have same_graph : graph.matchingOverlayGraph switched.val.2.1 switched.val.2.2 =
      graph.matchingOverlayGraph term.val.2.1 term.val.2.2 :=
    graph.switchMatchingComponent_overlayGraph component term.val.2.1 term.val.2.2
  have reach : (graph.matchingOverlayGraph term.val.2.1 term.val.2.2).Reachable (Sum.inl term.val.1)
      (Sum.inl switched.val.1) :=
    graph.matchingOverlayPartner_reachable (graph.termPerfectFirst term) (graph.termPerfectSecond term) (graph.termRoot term)
  have backReach : (graph.matchingOverlayGraph switched.val.2.1 switched.val.2.2).Reachable
      (Sum.inl switched.val.1) (Sum.inl term.val.1) := by
    rw [same_graph]
    exact reach.symm
  have sameComponent : graph.termComponent switched = component := by
    ext vertex
    change (graph.matchingOverlayGraph switched.val.2.1 switched.val.2.2).Reachable
        (Sum.inl switched.val.1) vertex ↔
      (graph.matchingOverlayGraph term.val.2.1 term.val.2.2).Reachable (Sum.inl term.val.1) vertex
    rw [same_graph]
    exact ⟨fun h => reach.trans h, fun h => reach.symm.trans h⟩
  let back :
      ↥(matchingDifferencePorts (binaryToggleAt left switched.val.1) (binaryToggleAt right switched.val.1)) :=
    ⟨term.val.1, (mem_matchingDifferencePorts_toggle_iff left right switched.val.1 term.val.1).mpr
      (graph.termDifferent term)⟩
  have backPort : (graph.termPartner switched).val = term.val.1 := by
    have same := graph.matchingOverlayPartner_eq_of_reachable (graph.termPerfectFirst switched)
      (graph.termPerfectSecond switched) (graph.termRoot switched) back (graph.termPartner_ne term).symm backReach
    exact congrArg Subtype.val same
  apply Subtype.ext
  change (graph.matchgateIdentitySwitch switched).val = term.val
  apply Prod.ext
  · exact backPort
  · apply Prod.ext
    · change graph.switchMatchingComponent (graph.termComponent switched) switched.val.2.1 switched.val.2.2 =
        term.val.2.1
      rw [sameComponent]
      exact graph.switchMatchingComponent_twice component term.val.2.1 term.val.2.2
    · change graph.switchMatchingComponent (graph.termComponent switched) switched.val.2.2 switched.val.2.1 =
        term.val.2.2
      rw [sameComponent]
      exact graph.switchMatchingComponent_twice component term.val.2.2 term.val.2.1

/-- An embedding must ensure that two distinct overlay components
cannot have interleaving ordered boundary endpoints. -/
def MatchingOverlaysNoncrossing : Prop :=
  ∀ (left right : Fin n → Fin 2) (first second : Finset (Fin e))
    (perfectFirst : graph.IsPerfectMatching left first)
    (perfectSecond : graph.IsPerfectMatching right second)
    (a p : ↥(matchingDifferencePorts left right)),
    a < p → p < graph.matchingOverlayPartner perfectFirst perfectSecond a →
      a < graph.matchingOverlayPartner perfectFirst perfectSecond p ∧
        graph.matchingOverlayPartner perfectFirst perfectSecond p <
          graph.matchingOverlayPartner perfectFirst perfectSecond a

private theorem termRank_partner_sign [Field K] (noncrossing : graph.MatchingOverlaysNoncrossing)
    (term : graph.MatchgateTerm left right) :
    (-1 : K) ^ ((matchingDifferencePorts left right).filter (· < (graph.termPartner term).val)).card =
      -(-1 : K) ^ ((matchingDifferencePorts left right).filter (· < term.val.1)).card := by
  let ports := matchingDifferencePorts (binaryToggleAt left term.val.1) (binaryToggleAt right term.val.1)
  let root := graph.termRoot term
  let partner := graph.matchingOverlayPartner (graph.termPerfectFirst term) (graph.termPerfectSecond term)
  let other := partner root
  have involutive := graph.matchingOverlayPartner_involutive (graph.termPerfectFirst term) (graph.termPerfectSecond term)
  have different (p : ↥ports) : partner p ≠ p := fun same =>
    graph.matchingOverlayPartner_ne (graph.termPerfectFirst term) (graph.termPerfectSecond term) p
      (congrArg Subtype.val same)
  have interval (p : ↥ports) :
      Even (ports.filter (fun r => p.val < r ∧ r < (partner p).val)).card :=
    matchingBoundaryInterval_even_of_noncrossing ports partner involutive different
      (noncrossing _ _ _ _ (graph.termPerfectFirst term) (graph.termPerfectSecond term)) p
  have sign (p : ↥ports) (order : p.val < (partner p).val) :
      (-1 : K) ^ (ports.filter (· < (partner p).val)).card =
        -(-1 : K) ^ (ports.filter (· < p.val)).card :=
    matchingBoundaryRank_sign_neg_of_even_interval ports _ _ p.property order (interval p)
  have hsign :
      (-1 : K) ^ (ports.filter (· < other.val)).card =
        -(-1 : K) ^ (ports.filter (· < root.val)).card := by
    rcases lt_or_gt_of_ne (graph.termPartner_ne term).symm with order | order
    · exact sign root order
    · have back : partner other = root := involutive root
      have reordered : other.val < (partner other).val := by rwa [back]
      have h := sign other reordered
      rw [back] at h
      rw [h, neg_neg]
  have same : ports = matchingDifferencePorts left right := matchingDifferencePorts_toggle left right term.val.1
  exact (congrArg (fun ports' : Finset (Fin n) =>
    (-1 : K) ^ (ports'.filter (· < other.val)).card =
      -(-1 : K) ^ (ports'.filter (· < root.val)).card) same) ▸ hsign

/-- Switching preserves the product of the matching weights and
negates the ordered rank sign. -/
theorem matchgateIdentitySwitch_weight_neg [Field K] (noncrossing : graph.MatchingOverlaysNoncrossing)
    (term : graph.MatchgateTerm left right) :
    let weight (t : graph.MatchgateTerm left right) :=
      (-1 : K) ^ ((matchingDifferencePorts left right).filter (· < t.val.1)).card *
        ((∏ row ∈ t.val.2.1, graph.weight row) * ∏ row ∈ t.val.2.2, graph.weight row)
    weight (graph.matchgateIdentitySwitch term) = -weight term := by
  change (-1 : K) ^ ((matchingDifferencePorts left right).filter (· < (graph.termPartner term).val)).card *
      ((∏ row ∈ graph.switchMatchingComponent (graph.termComponent term) term.val.2.1 term.val.2.2, graph.weight row) *
        ∏ row ∈ graph.switchMatchingComponent (graph.termComponent term) term.val.2.2 term.val.2.1, graph.weight row) =
    -((-1 : K) ^ ((matchingDifferencePorts left right).filter (· < term.val.1)).card *
      ((∏ row ∈ term.val.2.1, graph.weight row) * ∏ row ∈ term.val.2.2, graph.weight row))
  rw [graph.switchMatchingComponent_product, graph.termRank_partner_sign noncrossing term, neg_mul]

end

end SymPlGH.Bridge.OrderedOpenWeightedGraph
