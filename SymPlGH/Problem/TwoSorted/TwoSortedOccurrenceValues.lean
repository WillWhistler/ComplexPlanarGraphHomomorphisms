module

public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceNumbering
public import SymPlGH.Problem.TwoSorted.TwoSortedPhysicalBoundary
public import SymPlGH.Problem.WeightedRootedAttachment
public import SymPlGH.Core.Finite.FinitePinnedAssignmentSum

/-!
# Compare a numbered bipartite tensor with its occurrence sum

A sort indicator restricts the ambient symmetric block to the two
separate shores, including isolated vertices. The vertex numbering
keeps the given boundary pins and graph weights.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]
  {l r n : ℕ} {K : Type} [Field K]

open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag_finSumFinEquiv shoredAssignment shoredAssignmentEquiv
  weight_of_pinProducts nativeColourTag)

/-- Extend a field by zero away from the declared shore. -/
def sideSupportedWeight (side : Bool) (weight : Fin (l+r) → K) (x : Fin (l+r)) : K :=
  if nativeColourTag x = boolShoreTag side then weight x else 0

private theorem weightedPinnedGraphValue_eq_sortedSum (graph : PlanarHom.MultiGraph V E)
    (side : V → Bool) (kernel : Fin (l+r) → Fin (l+r) → K) (weight : V → Fin (l+r) → K)
    (ports : Fin n → V) (pins : Fin n → Fin (l+r)) :
    weightedPinnedGraphValue graph kernel (fun v => sideSupportedWeight (side v) (weight v)) ports pins =
      ∑ f : {f : V → Fin (l+r) // ∀ v, nativeColourTag (f v) = boolShoreTag (side v)},
        (∏ i, if f.val (ports i) = pins i then (1 : K) else 0) *
          (∏ v, weight v (f.val v)) * ∏ e, kernel (f.val (graph.src e)) (f.val (graph.dst e)) := by
  let selected (a : V → Fin (l+r)) := ∀ v, nativeColourTag (a v) = boolShoreTag (side v)
  let _ : DecidablePred selected := fun a => Classical.propDecidable (selected a)
  let term (a : V → Fin (l+r)) :=
    (∏ i, if a (ports i) = pins i then (1 : K) else 0) *
      (∏ v, weight v (a v)) * ∏ e, kernel (a (graph.src e)) (a (graph.dst e))
  unfold weightedPinnedGraphValue
  calc
    _ = ∑ f : V → Fin (l+r), @ite K (selected f) (Classical.propDecidable (selected f)) (term f) 0 := by
      refine Finset.sum_congr (Finset.ext fun f => by simp only [Finset.mem_univ]) ?_
      intro f _
      by_cases good : ∀ v, nativeColourTag (f v) = boolShoreTag (side v)
      · rw [ite_eq_left (show selected f from good)]
        simp only [sideSupportedWeight,good,ite_true,term]
        congr 1
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        by_cases same : f (ports i) = pins i <;> simp [same]
      · obtain ⟨v,wrong⟩ := not_forall.mp good
        have vanishes : (∏ v, sideSupportedWeight (side v) (weight v) (f v)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) (by simp [sideSupportedWeight,wrong])
        rw [vanishes,mul_zero,zero_mul,ite_eq_right (show ¬ selected f from good)]
    _ = ∑ f : {f : V → Fin (l+r) // selected f}, term f.val :=
      SymPlGH.Core.finite_predicate_sum selected term
    _ = _ := by
      refine Finset.sum_congr (Finset.ext fun f => by simp only [Finset.mem_univ]) ?_
      intro f _
      unfold term
      congr 1

namespace ShoreOccurrenceGraph

variable (G : ShoreOccurrenceGraph V E) {code : GraphCode} {valid : code.Valid}
  (rename : IncidenceEquiv G.graph (toPlanarHomGraph (code.toGraph valid)))
  (sideRead : ∀ v, shoreSide (rename.vertex v) = G.side v)

private def assignments :
    ((Fin code.leftVertices → Fin l) × (Fin code.rightVertices → Fin r)) ≃
      {f : V → Fin (l+r) // ∀ v, nativeColourTag (f v) = boolShoreTag (G.side v)} :=
  shoredAssignmentEquiv.trans ((rename.vertex.symm.arrowCongr (Equiv.refl (Fin (l+r)))).subtypeEquiv (by
    intro f
    change (∀ v, nativeColourTag (f v) = boolShoreTag (shoreSide v)) ↔
      ∀ v, nativeColourTag (f (rename.vertex v)) = boolShoreTag (G.side v)
    constructor
    · intro h v
      exact (h (rename.vertex v)).trans (congrArg boolShoreTag (sideRead v))
    · intro h v
      have read := h (rename.vertex.symm v)
      rw [Equiv.apply_symm_apply] at read
      exact read.trans (congrArg boolShoreTag (by
        simpa only [Equiv.apply_symm_apply] using (sideRead (rename.vertex.symm v)).symm))))

omit [Fintype V] [Fintype E] in
private theorem assignments_apply
    (a : (Fin code.leftVertices → Fin l) × (Fin code.rightVertices → Fin r)) (v : V) :
    (G.assignments rename sideRead a).val v = finSumFinEquiv (shoredAssignment a (rename.vertex v)) := rfl

/-- The field on a numbered left site reads the same abstract
vertex and left colour. -/
def leftWeight (weight : V → Fin (l+r) → K) (v : Fin code.leftVertices) (x : Fin l) : K :=
  weight (rename.vertex.symm (.inl v)) (finSumFinEquiv (Sum.inl x))

/-- The weight of a numbered right vertex, read from the vertex weights. -/
def rightWeight (weight : V → Fin (l+r) → K) (v : Fin code.rightVertices) (y : Fin r) : K :=
  weight (rename.vertex.symm (.inr v)) (finSumFinEquiv (Sum.inr y))

include sideRead in
set_option backward.isDefEq.respectTransparency false in
/-- The abstract supported sum is exactly the numbered pinned
rectangular sum, extended by zero at wrong-shore assignments. -/
theorem weightedPinnedGraphValue_eq_numbered (kernel : Fin l → Fin r → K)
    (weight : V → Fin (l+r) → K) (ports : Fin n ↪ V) (word : Fin n → Bool)
    (typed : ∀ i, G.side (ports i) = word i) (pins : Fin n → Fin l ⊕ Fin r) :
    let numberedPorts := ports.trans rename.vertex.toEmbedding
    weightedPinnedGraphValue G.graph (symmetricBlock kernel)
        (fun v => sideSupportedWeight (G.side v) (weight v)) ports (finSumFinEquiv ∘ pins) =
      if ∀ i, shoreSide (pins i) = word i then
        code.weightedBaseValue valid kernel
          (fun v x => G.leftWeight rename weight v x * pinIndicator (boundaryLeftPin numberedPorts pins v) x)
          (fun v y => G.rightWeight rename weight v y * pinIndicator (boundaryRightPin numberedPorts pins v) y)
      else 0 := by
  dsimp only
  rw [weightedPinnedGraphValue_eq_sortedSum]
  by_cases compatible : ∀ i, shoreSide (pins i) = word i
  · rw [ite_eq_left compatible]
    let expanded := ports.trans rename.vertex.toEmbedding
    have wellTyped (i : Fin n) : shoreSide (pins i) = shoreSide (expanded i) :=
      (compatible i).trans (((sideRead (ports i)).trans (typed i)).symm)
    symm
    unfold GraphCode.weightedBaseValue
    let edge (a : (Fin code.leftVertices → Fin l) × (Fin code.rightVertices → Fin r)) :=
      ∏ e : Fin code.edges.length, kernel
        (a.1 ⟨(code.edges.get e).1,(valid e).1⟩)
        (a.2 ⟨(code.edges.get e).2,(valid e).2⟩)
    let term (a : (Fin code.leftVertices → Fin l) × (Fin code.rightVertices → Fin r)) :=
      edge a *
      (∏ v, G.leftWeight rename weight v (a.1 v) * pinIndicator (boundaryLeftPin expanded pins v) (a.1 v)) *
      (∏ v, G.rightWeight rename weight v (a.2 v) * pinIndicator (boundaryRightPin expanded pins v) (a.2 v))
    change (∑ left, ∑ right, term (left,right)) = _
    rw [← Fintype.sum_prod_type term]
    refine Finset.sum_equiv (G.assignments rename sideRead) (fun _ => by simp only [Finset.mem_univ]) ?_
    intro a _
    have pinFactors :
        (∏ i, if (G.assignments rename sideRead a).val (ports i) = (finSumFinEquiv ∘ pins) i then (1 : K) else 0) =
          ∏ i, if shoredAssignment a (expanded i) = pins i then (1 : K) else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [G.assignments_apply,Function.comp_apply,
        Function.Embedding.trans_apply,Equiv.toEmbedding_apply,finSumFinEquiv.injective.eq_iff,expanded]
    have vertexFactors :
        (∏ v : V, weight v ((G.assignments rename sideRead a).val v)) =
          (∏ v : Fin code.leftVertices, G.leftWeight rename weight v (a.1 v)) *
            ∏ v : Fin code.rightVertices, G.rightWeight rename weight v (a.2 v) := by
      rw [← rename.vertex.symm.prod_comp
        (fun v => weight v ((G.assignments rename sideRead a).val v)),Fintype.prod_sum_type]
      simp only [G.assignments_apply,Equiv.apply_symm_apply]
      rfl
    have edgeFactors :
        (∏ e : E, symmetricBlock kernel ((G.assignments rename sideRead a).val (G.graph.src e))
          ((G.assignments rename sideRead a).val (G.graph.dst e))) = edge a := by
      apply Fintype.prod_equiv rename.edge
      intro e
      rw [G.assignments_apply,G.assignments_apply,← rename.src_eq,← rename.dst_eq]
      exact symmetricBlock_left_right kernel _ _
    rw [pinFactors,← weight_of_pinProducts expanded pins wellTyped a,vertexFactors,edgeFactors]
    simp only [term,Finset.prod_mul_distrib]
    ring
  · obtain ⟨i,wrong⟩ := not_forall.mp compatible
    rw [ite_eq_right compatible]
    apply Finset.sum_eq_zero
    intro f _
    have differs : f.val (ports i) ≠ (finSumFinEquiv ∘ pins) i := by
      intro eq
      apply wrong
      apply boolShoreTag_injective
      have h := f.property (ports i)
      rw [eq,Function.comp_apply,nativeColourTag_finSumFinEquiv,typed] at h
      exact h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right differs),zero_mul,zero_mul]

end ShoreOccurrenceGraph
end SymPlGH.TwoSorted
