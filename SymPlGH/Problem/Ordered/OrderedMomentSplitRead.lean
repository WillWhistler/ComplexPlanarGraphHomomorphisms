module

public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead

/-!
# Reading the class sum of a split graph

After grouping the physical phases, the remaining assignments
are class assignments of the original host. Positive degree
forces a shore at every private site. The pinned sums therefore
agree with the numbered two-shore weighted reading.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

/-- With the boundary vertices as ports, the weighted pinned graph value at pins is the sum over
    assignments of the internal vertices of the product of the vertex weights and the edge kernels. -/
theorem weightedPinnedGraphValue_inl {n : ℕ} {V E C K : Type}
    [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
    (G : MultiGraph (Fin n ⊕ V) E) (kernel : C → C → K)
    (weight : (Fin n ⊕ V) → C → K) (pins : Fin n → C) :
    weightedPinnedGraphValue G kernel weight Sum.inl pins =
      ∑ f : V → C, let a := Sum.elim pins f
        (∏ v, weight v (a v)) * ∏ e, kernel (a (G.src e)) (a (G.dst e)) := by
  let term (a : Fin n ⊕ V → C) :=
    (∏ v, weight v (a v)) * ∏ e, kernel (a (G.src e)) (a (G.dst e))
  refine Eq.trans ?_ (sum_pinnedBoundary (pins := pins) term)
  unfold weightedPinnedGraphValue
  refine Finset.sum_congr (Finset.ext fun f => by simp only [Finset.mem_univ]) ?_
  intro a _
  by_cases valid : ∀ i, a (.inl i) = pins i
  · rw [ite_eq_left valid]
    simp only [valid,ite_true,Finset.prod_const_one,one_mul,term]
  · obtain ⟨i,bad⟩ := not_forall.mp valid
    have zero : (∏ i, if a (.inl i) = pins i then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right bad)
    simp only [zero,zero_mul,ite_eq_right valid]

end SymPlGH

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.OrderedMomentSplit

open PlanarCounting.Statement (ExactFieldPresentation toPlanarHomGraph)
open SymPlGH.GHStatement PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d n : ℕ} {D : TwinPhaseCompletionData F l r c d}
    {word : Fin n → Bool} {H : D.MomentBoundary (word := word)} (S : D.OrderedMomentSplit H)

private def hostShore : Fin n ⊕ PrivateSites H → Bool :=
  orderedGraphShore H.input.graph H.ports

private def hostOccurrence : ShoreOccurrenceGraph (Fin n ⊕ PrivateSites H)
    (Fin H.input.graph.val.edges.length) where
  graph := splitHost H
  side := hostShore (H := H)
  sourceLeft := orderedGraphShore_source H.input.graph H.ports
  targetRight := orderedGraphShore_target H.input.graph H.ports

include S in
private theorem classRead_shores (pins : Fin n → Fin c ⊕ Fin d)
    (fits : ∀ i, shoreSide (pins i) = word i) (f : PrivateSites H → Fin c ⊕ Fin d)
    (live : (∏ e, D.forwardClassBlock (Sum.elim pins f ((splitHost H).src e))
      (Sum.elim pins f ((splitHost H).dst e))) ≠ 0) :
    ∀ v, shoreSide (Sum.elim pins f v) = hostShore (H := H) v := by
  rintro (i | v)
  · exact (fits i).trans (H.typed i).symm
  · let a := Sum.elim pins f
    have positive : 0 < S.ordering.degree (.inr v) := by
      rw [← S.total v]
      let first : Fin ((privateMomentWord H v).tailLength+1) := ⟨0,Nat.succ_pos _⟩
      exact (S.positive v first).trans_le
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ first))
    let dart := S.ordering.darts ⟨.inr v,⟨0,positive⟩⟩
    have hit : (splitHost H).dartVertex dart = .inr v := S.ordering.darts_vertex _
    rcases split : dart with ⟨edge,side⟩
    rw [split] at hit
    have edgeLive : D.forwardClassBlock (a ((splitHost H).src edge))
        (a ((splitHost H).dst edge)) ≠ 0 :=
      fun zero => live (Finset.prod_eq_zero (Finset.mem_univ edge) zero)
    have ends := D.forwardClassBlock_shores _ _ edgeLive
    cases side
    · change (splitHost H).src edge = .inr v at hit
      rw [← hit,hostShore,orderedGraphShore_source]
      exact ends.1
    · change (splitHost H).dst edge = .inr v at hit
      rw [← hit,hostShore,orderedGraphShore_target]
      exact ends.2

set_option maxHeartbeats 300000 in
/-- The class sum with split moments reads the same typed,
ordered boundary as the original host. -/
theorem classSum_eq_weightedRead (pins : Fin n → Fin c ⊕ Fin d)
    (fits : ∀ i, shoreSide (pins i) = word i) :
    (∑ f : PrivateSites H → Fin c ⊕ Fin d,
      let a := Sum.elim pins f
      (∏ e, D.forwardClassBlock (a ((splitHost H).src e)) (a ((splitHost H).dst e))) *
        ∏ v, ∏ i, D.physicalClassMoment (f v) (S.size v i)) =
      H.weightedRead D.core (fun v x => S.weight (.inl v) (.inl x))
        (fun v x => S.weight (.inr v) (.inr x)) pins := by
  let graph := hostOccurrence (H := H)
  let labels := orderedPortVertexEquiv H.ports
  let inc := ((toPlanarHomGraph (H.input.graph.val.toGraph
    (Classical.choose H.input.graph.property))).reindexEquiv labels.symm (Equiv.refl _)).symm
  let ports : Fin n ↪ Fin n ⊕ PrivateSites H := Function.Embedding.inl
  let weight (v : Fin n ⊕ PrivateSites H) (x : Fin (c+d)) :=
    S.weight (labels v) (finSumFinEquiv.symm x)
  have reads := graph.weightedPinnedGraphValue_eq_numbered inc (fun _ => rfl)
    D.core weight ports word H.typed pins
  have left : graph.leftWeight inc weight = fun v x => S.weight (.inl v) (.inl x) := by
    funext v x
    change S.weight (labels (labels.symm (.inl v))) (finSumFinEquiv.symm (finSumFinEquiv (.inl x))) = _
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have right : graph.rightWeight inc weight = fun v x => S.weight (.inr v) (.inr x) := by
    funext v x
    change S.weight (labels (labels.symm (.inr v))) (finSumFinEquiv.symm (finSumFinEquiv (.inr x))) = _
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have portRead : ports.trans inc.vertex.toEmbedding = H.ports := by
    apply Function.Embedding.ext
    intro i
    rfl
  rw [left,right,portRead] at reads
  change weightedPinnedGraphValue (splitHost H) (symmetricBlock D.core)
      (fun v => sideSupportedWeight (hostShore (H := H) v) (weight v))
      Sum.inl (finSumFinEquiv ∘ pins) = _ at reads
  rw [weightedPinnedGraphValue_inl] at reads
  refine Eq.trans ?_ reads
  let colourEquiv :=
    (Equiv.refl (PrivateSites H)).arrowCongr (finSumFinEquiv : Fin c ⊕ Fin d ≃ Fin (c+d))
  refine Finset.sum_equiv colourEquiv (fun _ => by simp only [Finset.mem_univ]) ?_
  intro f _
  let a := Sum.elim pins f
  have renumbered (v : Fin n ⊕ PrivateSites H) :
      Sum.elim (finSumFinEquiv ∘ pins) (colourEquiv f) v = finSumFinEquiv (a v) := by
    rcases v with i | v <;> rfl
  dsimp only
  simp only [renumbered,sideSupportedWeight]
  by_cases correct : ∀ v, shoreSide (a v) = hostShore (H := H) v
  · have sameEdge (e : Fin H.input.graph.val.edges.length) :
        symmetricBlock D.core (finSumFinEquiv (a ((splitHost H).src e)))
            (finSumFinEquiv (a ((splitHost H).dst e))) =
          D.forwardClassBlock (a ((splitHost H).src e)) (a ((splitHost H).dst e)) := by
      have left := (correct ((splitHost H).src e)).trans (graph.sourceLeft e)
      have right := (correct ((splitHost H).dst e)).trans (graph.targetRight e)
      rcases readSource : a ((splitHost H).src e) with i | i <;>
        rcases readTarget : a ((splitHost H).dst e) with j | j <;>
        simp_all [forwardClassBlock,shoreSide]
    have weights :
        (∏ v, if nativeColourTag (finSumFinEquiv (a v)) = boolShoreTag (hostShore (H := H) v) then
          weight v (finSumFinEquiv (a v)) else 0) =
          ∏ v : PrivateSites H, ∏ i, D.physicalClassMoment (f v) (S.size v i) := by
      simp only [nativeColourTag_finSumFinEquiv,correct,ite_true,weight,Equiv.symm_apply_apply]
      rw [Fintype.prod_sum_type]
      change ((∏ i : Fin n, S.weight (H.ports i) (pins i)) *
        ∏ v : PrivateSites H, S.weight v.val (f v)) = _
      simp only [S.weight_terminal,Finset.prod_const_one,one_mul,S.weight_private]
    change ((∏ e, D.forwardClassBlock (a ((splitHost H).src e)) (a ((splitHost H).dst e))) *
        ∏ v, ∏ i, D.physicalClassMoment (f v) (S.size v i)) =
      ((∏ v, if nativeColourTag (finSumFinEquiv (a v)) = boolShoreTag (hostShore (H := H) v) then
        weight v (finSumFinEquiv (a v)) else 0) *
          ∏ e, symmetricBlock D.core (finSumFinEquiv (a ((splitHost H).src e)))
            (finSumFinEquiv (a ((splitHost H).dst e))))
    rw [weights]
    simp only [sameEdge]
    exact mul_comm _ _
  · obtain ⟨v,bad⟩ := not_forall.mp correct
    have wrongTag : nativeColourTag (finSumFinEquiv (a v)) ≠ boolShoreTag (hostShore (H := H) v) :=
      fun eq => bad (boolShoreTag_injective ((nativeColourTag_finSumFinEquiv (a v)).symm.trans eq))
    have zeroWeight :
        (∏ v, if nativeColourTag (finSumFinEquiv (a v)) = boolShoreTag (hostShore (H := H) v) then
            weight v (finSumFinEquiv (a v)) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right wrongTag)
    have zeroEdges : (∏ e, D.forwardClassBlock (a ((splitHost H).src e))
        (a ((splitHost H).dst e))) = 0 := by
      by_contra nonzero
      exact bad (S.classRead_shores pins fits f nonzero v)
    change ((∏ e, D.forwardClassBlock (a ((splitHost H).src e)) (a ((splitHost H).dst e))) *
        ∏ v, ∏ i, D.physicalClassMoment (f v) (S.size v i)) =
      ((∏ v, if nativeColourTag (finSumFinEquiv (a v)) = boolShoreTag (hostShore (H := H) v) then
        weight v (finSumFinEquiv (a v)) else 0) *
          ∏ e, symmetricBlock D.core (finSumFinEquiv (a ((splitHost H).src e)))
            (finSumFinEquiv (a ((splitHost H).dst e))))
    rw [zeroWeight,zeroEdges,zero_mul,zero_mul]

end SymPlGH.TwoSorted.TwinPhaseCompletionData.OrderedMomentSplit
