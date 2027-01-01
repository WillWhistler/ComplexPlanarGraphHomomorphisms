module

public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead
public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent

/-!
# Renumber an actual marked diagram

The same typed vertices retain their complete mark words. The
incidence equivalence preserves all parallel edge occurrences,
the original ordered ports, and their signed residue currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

/-- A change of incidence numbers that keeps the shore and the
literal mark list at every vertex. -/
structure FieldedIncidenceEquiv (I J : FieldedInput P) where
  incidence : IncidenceEquiv (toPlanarHomGraph (I.graph.val.toGraph (Classical.choose I.graph.property)))
    (toPlanarHomGraph (J.graph.val.toGraph (Classical.choose J.graph.property)))
  shore : ∀ v, shoreSide (incidence.vertex v) = shoreSide v
  leftWord : ∀ v, Sum.elim I.leftMarks (fun _ => []) v = Sum.elim J.leftMarks (fun _ => []) (incidence.vertex v)
  rightWord : ∀ v, Sum.elim (fun _ => []) I.rightMarks v = Sum.elim (fun _ => []) J.rightMarks (incidence.vertex v)

namespace FieldedIncidenceEquiv

variable {I J : FieldedInput P} (E : FieldedIncidenceEquiv I J)

private theorem degree_numbered (I : FieldedInput P) (v : ShoreVertices I.graph.val) :
    boundaryVertexDegree I.graph.val v =
      (toPlanarHomGraph (I.graph.val.toGraph (Classical.choose I.graph.property))).degree v := by
  cases v with
  | inl v => exact I.graph.val.leftDegree_eq_multigraphDegree (Classical.choose I.graph.property) v
  | inr v => exact I.graph.val.rightDegree_eq_multigraphDegree (Classical.choose I.graph.property) v

/-- An incidence equivalence preserves vertex degrees. -/
theorem degree (v : ShoreVertices I.graph.val) :
    boundaryVertexDegree J.graph.val (E.incidence.vertex v) = boundaryVertexDegree I.graph.val v := by
  rw [degree_numbered,degree_numbered,E.incidence.degree_eq]

/-- An incidence equivalence preserves vertex currents. -/
theorem current (R : ResiduePalette P) (v : ShoreVertices I.graph.val) :
    R.vertexCurrent J (E.incidence.vertex v) = R.vertexCurrent I v := by
  unfold ResiduePalette.vertexCurrent
  rw [E.degree,E.leftWord,E.rightWord]

variable {R : ResiduePalette P} {n : ℕ} {word : Fin n → Bool}
    (G : ResidueBoundaryGadget R word)

abbrev movedPorts (E : FieldedIncidenceEquiv G.input J) :=
  G.ports.trans E.incidence.vertex.toEmbedding

theorem moved_legal (E : FieldedIncidenceEquiv G.input J) :
    R.LawOffBoundary J (Set.range (movedPorts G E)) := by
  have off (v : ShoreVertices G.input.graph.val) (outside : E.incidence.vertex v ∉ Set.range (movedPorts G E)) :
      v ∉ Set.range G.ports := by
    rintro ⟨i,atPort⟩
    exact outside ⟨i,congrArg E.incidence.vertex atPort⟩
  constructor
  · intro x outside
    obtain ⟨v,read⟩ := E.incidence.vertex.surjective (.inl x)
    have oldOutside : v ∉ Set.range G.ports := off v (read ▸ outside)
    have degree := E.degree v
    have marks := E.leftWord v
    have side := E.shore v
    rw [read] at degree marks side
    rcases v with a | a
    · change G.input.leftMarks a = J.leftMarks x at marks
      change J.graph.val.leftDegree x = G.input.graph.val.leftDegree a at degree
      rw [← marks,degree]
      exact G.legal.1 a oldOutside
    · cases side
  · intro x outside
    obtain ⟨v,read⟩ := E.incidence.vertex.surjective (.inr x)
    have oldOutside : v ∉ Set.range G.ports := off v (read ▸ outside)
    have degree := E.degree v
    have marks := E.rightWord v
    have side := E.shore v
    rw [read] at degree marks side
    rcases v with a | a
    · cases side
    · change G.input.rightMarks a = J.rightMarks x at marks
      change J.graph.val.rightDegree x = G.input.graph.val.rightDegree a at degree
      rw [← marks,degree]
      exact G.legal.2 a oldOutside

/-- Use the actual drawing at the new shore and incidence numbers. -/
def boundary (E : FieldedIncidenceEquiv G.input J) : ResidueBoundaryGadget R word where
  input := J
  ports := movedPorts G E
  typed i := (E.shore (G.ports i)).trans (G.typed i)
  ordered := by
    obtain ⟨d,nonnegative,curves,axis,order⟩ := G.ordered
    let old : SymPlGH.OrderedPortDrawing
        (toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))) G.ports :=
      ⟨d,nonnegative,curves,axis,order⟩
    let moved := old.transport E.incidence
    exact ⟨moved.drawing,moved.nonnegative,moved.curves,moved.axis,moved.order⟩
  legal := moved_legal G E

/-- An incidence equivalence preserves boundary port currents. -/
theorem boundary_current (E : FieldedIncidenceEquiv G.input J) (i : Fin n) :
    (boundary G E).portCurrent i = G.portCurrent i :=
  E.current R (G.ports i)

private abbrev markedWeight (I : FieldedInput P) (v : ShoreVertices I.graph.val) :
    Fin (l+r) → P.field.K :=
  sideSupportedWeight (shoreSide v)
    (mergeShoreWeights (fun a => gradedProductTable P.leftFields (I.leftMarks a))
      (fun b => gradedProductTable P.rightFields (I.rightMarks b)) v)

private theorem markedWeight_eq (E : FieldedIncidenceEquiv I J) (v : ShoreVertices I.graph.val) :
    markedWeight I v = markedWeight J (E.incidence.vertex v) := by
  have left := E.leftWord v
  have right := E.rightWord v
  have typed := E.shore v
  rcases image : E.incidence.vertex v with j | j
  · rw [image] at left typed
    rcases v with i | i
    · change I.leftMarks i = J.leftMarks j at left
      apply congrArg (sideSupportedWeight false)
      funext x
      obtain ⟨pin,rfl⟩ := finSumFinEquiv.surjective x
      cases pin <;> simp [mergeShoreWeights,left]
    · cases typed
  · rw [image] at right typed
    rcases v with i | i
    · cases typed
    · change I.rightMarks i = J.rightMarks j at right
      apply congrArg (sideSupportedWeight true)
      funext x
      obtain ⟨pin,rfl⟩ := finSumFinEquiv.surjective x
      cases pin <;> simp [mergeShoreWeights,right]

/-- Exact original-palette value at every unchanged boundary pin. -/
theorem boundary_tensor (E : FieldedIncidenceEquiv G.input J) (pins : Fin n → Fin l ⊕ Fin r) :
    (boundary G E).tensor pins = G.tensor pins := by
  rw [← (boundary G E).occurrenceSum_eq_tensor,← G.occurrenceSum_eq_tensor]
  rw [weightedPinnedGraphValue_reindex E.incidence]
  change weightedPinnedGraphValue _ _ (markedWeight J) _ _ =
    weightedPinnedGraphValue _ _ (markedWeight G.input ∘ E.incidence.vertex.symm) _ _
  have exactWeight : markedWeight J = markedWeight G.input ∘ E.incidence.vertex.symm := by
    funext v
    obtain ⟨u,rfl⟩ := E.incidence.vertex.surjective v
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact (markedWeight_eq E u).symm
  rw [exactWeight]
  rfl

end FieldedIncidenceEquiv
end SymPlGH.TwoSorted
