module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateMatchingSwitch
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedGraphMatchgateBoundary

/-!
# Cancellation in each ordered graph matchgate identity

Expanding each product of two matching partition functions gives the
finite sum over matching pairs at the marked port. A noninterleaving
overlay pairs the terms by the component switch.
-/

@[expose] public section

namespace SymPlGH.Bridge.OrderedOpenWeightedGraph

open SymPlGH.Algorithm.Pfaffian SymPlGH.GHStatement
open scoped Classical BigOperators symmDiff

noncomputable section

variable {K : Type} [Field K] {n m e : ℕ} (graph : OrderedOpenWeightedGraph K n m e)

private def matchingTermWeight (left right : Fin n → Fin 2)
    (term : Fin n × Finset (Fin e) × Finset (Fin e)) : K :=
  (-1 : K) ^ ((matchingDifferencePorts left right).filter (· < term.1)).card *
    ((∏ row ∈ term.2.1, graph.weight row) * ∏ row ∈ term.2.2, graph.weight row)

private theorem matchgateIdentityMatchingTerms_sum (left right : Fin n → Fin 2) :
    (∑ term ∈ graph.matchgateIdentityMatchingTerms left right, graph.matchingTermWeight left right term) =
      ∑ port ∈ matchingDifferencePorts left right,
        (-1 : K) ^ ((matchingDifferencePorts left right).filter (· < port)).card *
          graph.signature (binaryToggleAt left port) * graph.signature (binaryToggleAt right port) := by
  unfold matchgateIdentityMatchingTerms matchingDifferencePorts
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro port _
  by_cases different : left port ≠ right port
  · rw [ite_eq_left different]
    simp only [signature, Finset.sum_filter]
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    by_cases hfirst : graph.IsPerfectMatching (binaryToggleAt left port) first <;>
      by_cases hsecond : graph.IsPerfectMatching (binaryToggleAt right port) second <;>
      simp [matchingTermWeight, matchingDifferencePorts, different, hfirst, hsecond]
  · rw [ite_eq_right different]
    simp [different]

theorem matchgateIdentity_alternatingSum (left right : Fin n → Fin 2)
    (noncrossing : graph.MatchingOverlaysNoncrossing) :
    (∑ port ∈ matchingDifferencePorts left right,
        (-1 : K) ^ ((matchingDifferencePorts left right).filter (· < port)).card *
          graph.signature (binaryToggleAt left port) * graph.signature (binaryToggleAt right port)) = 0 := by
  rw [← graph.matchgateIdentityMatchingTerms_sum]
  refine Finset.sum_involution (fun data valid => (graph.matchgateIdentitySwitch ⟨data, valid⟩).val)
    ?_ ?_ ?_ ?_
  · intro data valid
    have h := graph.matchgateIdentitySwitch_weight_neg noncrossing ⟨data, valid⟩
    change graph.matchingTermWeight left right (graph.matchgateIdentitySwitch ⟨data, valid⟩).val =
      -graph.matchingTermWeight left right data at h
    rw [h, add_neg_cancel]
  · intro data valid _ equal
    exact graph.matchgateIdentitySwitch_ne ⟨data, valid⟩ (Subtype.ext equal)
  · intro data valid
    exact (graph.matchgateIdentitySwitch ⟨data, valid⟩).property
  · intro data valid
    exact congrArg Subtype.val (graph.matchgateIdentitySwitch_involutive ⟨data, valid⟩)

/-- The graph's deletion signature satisfies the public ordered
identities under noninterleaving of matching overlay components. -/
theorem deletionSignature_hasBinaryMatchgateIdentities_of_noncrossing
    (noncrossing : graph.MatchingOverlaysNoncrossing) :
    HasBinaryMatchgateIdentities (⟨n, graph.signature⟩ : SymPlGH.Statement.Signature K 2) := by
  intro width positions monotone left right cover
  let ports := matchingDifferencePorts left right
  have support : ports = binaryOneSupport left ∆ binaryOneSupport right := by
    ext port
    exact (mem_matchingDifferencePorts _ _ _).trans (binaryOneSupport_symmDiff_mem _ _ _).symm
  obtain ⟨size, _⟩ := differingPositions_orderEmbOfFin positions monotone left right cover
  let rankSum (port : Fin n) : K := (-1 : K) ^ (ports.filter (· < port)).card *
    graph.signature (binaryToggleAt left port) * graph.signature (binaryToggleAt right port)
  have exactSize : ports.card = width := support ▸ size
  have exactOrder : positions = ports.orderEmbOfFin exactSize := by
    apply Finset.orderEmbOfFin_unique exactSize _ monotone
    intro t
    exact (mem_matchingDifferencePorts _ _ _).mpr ((cover (positions t)).mp ⟨t, rfl⟩)
  have terms := sum_orderEmbOfFin ports exactSize rankSum
  rw [← exactOrder] at terms
  have vanishes : (∑ t : Fin width, rankSum (positions t)) = 0 :=
    terms.trans (graph.matchgateIdentity_alternatingSum left right noncrossing)
  change (∑ t : Fin width, (-1 : K) ^ (t.val + 1) *
    graph.signature (binaryToggleAt left (positions t)) *
    graph.signature (binaryToggleAt right (positions t))) = 0
  calc
    _ = -∑ t : Fin width, rankSum (positions t) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro t _
      have rank : (ports.filter (· < positions t)).card = t.val := by
        rw [exactOrder]
        exact card_filter_lt_orderEmbOfFin ports exactSize t
      dsimp only [rankSum]
      rw [rank, pow_succ]
      ring
    _ = 0 := by rw [vanishes, neg_zero]

/-- Complementing the boundary bits also transfers the proved
identities to the retained-vertex graph signature. -/
theorem retainedBoundarySignature_hasBinaryMatchgateIdentities_of_noncrossing
    (noncrossing : graph.MatchingOverlaysNoncrossing) :
    HasBinaryMatchgateIdentities graph.retainedBoundarySignature := by
  let deletion : SymPlGH.Statement.Signature K 2 := ⟨n, graph.signature⟩
  have shift := HasBinaryMatchgateIdentities.xorShift deletion
    (graph.deletionSignature_hasBinaryMatchgateIdentities_of_noncrossing noncrossing) (fun _ => 1)
  have formula : binaryXorShiftSignature deletion (fun _ => 1) = graph.retainedBoundarySignature := by
    change (⟨n, fun word => graph.signature (binaryXor word (fun _ => 1))⟩ :
      SymPlGH.Statement.Signature K 2) = ⟨n, graph.retainedBoundarySignature.table⟩
    congr 1
    funext word
    rw [graph.signature_eq_retainedBoundarySignature]
    have again : binaryXor (binaryXor word (fun _ => 1)) (fun _ => 1) = word := by
      funext port
      exact (show ∀ bit : Fin 2, (bit + 1) + 1 = bit by decide) (word port)
    exact congrArg (fun input : Fin n → Fin 2 => graph.retainedBoundarySignature.table input) again
  exact formula ▸ shift

end

end SymPlGH.Bridge.OrderedOpenWeightedGraph
