module

public import SymPlGH.Problem.Local.LocalBlockResidueRays
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge
public import SymPlGH.Decision.Negative.CandValue

/-!
# The tensor of a residue gadget as a two-mark sum on its ordered graph

Section 44 with Theorem 41.3 (the neutral tables are the tables of connected gadgets with
two bare terminals; the value of a fielded plane input is a sum over colourings
of the product of the block over the edges and of the fields at the vertices). For a gadget of a residue
palette over a square presentation, the tensor at correctly typed pins is the pinned sum on the plane graph
with the ports listed first (`graphWithOrderedPorts`), with the block on its edges, row end first, and the
product of the marked fields at each vertex (`tensor_eq_pinned`). With two ports carrying no fields, it is
the two-mark sum `Negative.gval` of that graph (`tensor_eq_gval`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (shoredAssignment weight_of_pinProducts)
open scoped Classical BigOperators

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P} {word : Fin n → Bool}

/-- The product of the marked fields at each vertex of a gadget. -/
def gadgetField (G : ResidueBoundaryGadget R word) :
    Fin G.input.graph.val.leftVertices ⊕ Fin G.input.graph.val.rightVertices → Fin q → P.field.K :=
  Sum.elim (fun v => gradedProductTable P.leftFields (G.input.leftMarks v))
    (fun v => gradedProductTable P.rightFields (G.input.rightMarks v))

/-- **The tensor of a gadget at typed pins is the pinned sum on its ordered graph** (D.6). -/
theorem tensor_eq_pinned (G : ResidueBoundaryGadget R word) (pins : Fin n → Fin q ⊕ Fin q)
    (correct : ∀ i, shoreSide (pins i) = word i) :
    G.tensor pins = weightedPinnedGraphValue (graphWithOrderedPorts G.input.graph G.ports) P.block
      (gadgetField G ∘ SymPlGH.TwoSorted.orderedPortVertexEquiv G.ports) Sum.inl (Sum.elim id id ∘ pins) := by
  let graph := G.input.graph
  let g := graph.val
  let valid := Classical.choose graph.property
  let numbered := toPlanarHomGraph (g.toGraph valid)
  let ports := G.ports
  let changeNames := SymPlGH.TwoSorted.orderedPortVertexEquiv ports
  let rename := numbered.reindexEquiv changeNames.symm (Equiv.refl _)
  let forgotten := Sum.elim id id ∘ pins
  have fits (i : Fin n) : shoreSide (pins i) = shoreSide (ports i) :=
    (correct i).trans (G.typed i).symm
  have orderPorts : rename.vertex ∘ ports = Sum.inl := by
    funext i
    exact changeNames.symm_apply_apply (.inl i)
  have renameValue := weightedPinnedGraphValue_reindex rename P.block (gadgetField G) ports forgotten
  change weightedPinnedGraphValue numbered P.block (gadgetField G) ports forgotten =
    weightedPinnedGraphValue (graphWithOrderedPorts G.input.graph G.ports) P.block
      (gadgetField G ∘ changeNames) (rename.vertex ∘ ports) forgotten at renameValue
  rw [orderPorts] at renameValue
  rw [← renameValue]
  rw [G.tensor_eq_weightedRead, ResidueBoundaryGadget.weightedRead, ite_eq_left correct]
  unfold GraphCode.weightedBaseValue weightedPinnedGraphValue
  let cost (a : (Fin g.leftVertices → Fin q) × (Fin g.rightVertices → Fin q)) : P.field.K :=
    (∏ e : Fin g.edges.length, P.block (a.1 ⟨(g.edges.get e).1, (valid e).1⟩) (a.2 ⟨(g.edges.get e).2, (valid e).2⟩)) *
      (∏ v, (gradedProductTable P.leftFields (G.input.leftMarks v) (a.1 v) *
        pinIndicator (boundaryLeftPin ports pins v) (a.1 v))) *
      (∏ v, (gradedProductTable P.rightFields (G.input.rightMarks v) (a.2 v) *
        pinIndicator (boundaryRightPin ports pins v) (a.2 v)))
  change (∑ a, ∑ b, cost (a, b)) = _
  rw [← Fintype.sum_prod_type cost]
  let name := (Equiv.sumArrowEquivProdArrow (Fin g.leftVertices) (Fin g.rightVertices) (Fin q)).symm
  let : DecidableEq (Fin g.leftVertices ⊕ Fin g.rightVertices) := fun a b => Classical.propDecidable (a = b)
  apply Fintype.sum_equiv name
  intro a
  have matchPin (i : Fin n) : shoredAssignment a (ports i) = pins i ↔
      name a (ports i) = forgotten i := by
    have typed := fits i
    rcases d : ports i with v | v <;> rcases c : pins i with x | x <;>
      simp [name, forgotten, shoredAssignment, d, c, shoreSide, Equiv.sumArrowEquivProdArrow] at typed ⊢
  dsimp only [cost]
  simp only [Finset.prod_mul_distrib]
  have pinProd := weight_of_pinProducts (K := P.field.K) ports pins fits a
  have fieldProd : (∏ v, gadgetField G v (name a v)) =
      (∏ v, gradedProductTable P.leftFields (G.input.leftMarks v) (a.1 v)) *
        ∏ v, gradedProductTable P.rightFields (G.input.rightMarks v) (a.2 v) := by
    rw [Fintype.prod_sum_type]
    rfl
  have pinEq : (∏ i, if shoredAssignment a (ports i) = pins i then (1 : P.field.K) else 0) =
      ∏ i, if name a (ports i) = forgotten i then (1 : P.field.K) else 0 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases same : shoredAssignment a (ports i) = pins i
    · simp only [ite_eq_left same, ite_eq_left ((matchPin i).mp same)]
    · simp only [ite_eq_right same, ite_eq_right (fun h => same ((matchPin i).mpr h))]
  rw [fieldProd]
  have edgeEq : (∏ e : Fin g.edges.length, P.block (a.1 ⟨(g.edges.get e).1, (valid e).1⟩)
      (a.2 ⟨(g.edges.get e).2, (valid e).2⟩)) =
      ∏ e, P.block (name a (numbered.src e)) (name a (numbered.dst e)) :=
    Finset.prod_congr rfl fun _ _ => rfl
  rw [edgeEq]
  have key := pinProd.trans pinEq
  convert congrArg (fun z => z * ((∏ v, gradedProductTable P.leftFields (G.input.leftMarks v) (a.1 v)) *
      ∏ v, gradedProductTable P.rightFields (G.input.rightMarks v) (a.2 v)) *
      ∏ e, P.block (name a (numbered.src e)) (name a (numbered.dst e))) key using 1
  · ring
  · congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> rfl

/-- **A pinned sum with the ports listed first is a two-mark sum** when the ports carry weight one. -/
theorem pinned_eq_gval {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [DecidableEq C] [CommRing K]
    (H : MultiGraph (Fin 2 ⊕ V) E) (W : Matrix C C K) (field : Fin 2 ⊕ V → C → K)
    (hport : ∀ i c, field (.inl i) c = 1) (x : Fin 2 → C) :
    weightedPinnedGraphValue H (fun a b => W a b) field Sum.inl x =
      SymPlGH.Decision.Negative.gval H W (fun v => field (.inr v)) x := by
  unfold weightedPinnedGraphValue SymPlGH.Decision.Negative.gval
  let split := Equiv.sumArrowEquivProdArrow (Fin 2) V C
  let : DecidableEq (Fin 2 ⊕ V) := fun a b => Classical.propDecidable (a = b)
  refine (Fintype.sum_equiv split.symm _ _ (fun _ => rfl)).symm.trans ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun f _ => ?_
    simp only [split, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Fintype.prod_sum_type, hport,
      Finset.prod_const_one, one_mul, Equiv.sumArrowEquivProdArrow_symm_apply_inr, ite_true]
    congr 1
  · intro y _ hy
    refine Finset.sum_eq_zero fun f _ => ?_
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hc
      push Not at hc
      exact hy (funext hc)
    refine mul_eq_zero_of_left (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _) _
    simp [split, hi]
  · simp

end SymPlGH.Decision.Compile.Bal.OddPal
