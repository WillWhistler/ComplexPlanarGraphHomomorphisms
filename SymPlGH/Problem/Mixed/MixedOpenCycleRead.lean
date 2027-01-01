module

public import SymPlGH.Core.GraphInsertionCharge
public import SymPlGH.Problem.Mixed.MixedCofacialExpansion
public import SymPlGH.Problem.Mixed.MixedTriangleNumbering
public import SymPlGH.Problem.PinnedGraphReindex

/-!
# Exact open values of the expanded mixed gadgets

The two terminals remain fixed while a cyclic ternary becomes three
directed edge occurrences. A common charge around each triangle
cancels at every vertex, including at either terminal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity.MixedCode
open scoped Classical BigOperators

/-- If binary edges carry charge zero and the three sides of each triangle carry the same charge,
    the expanded graph has zero charge divergence at every vertex. -/
theorem chargeDivergence_expandedGraph {V E R : Type} [Fintype E] [Fintype R]
    (src dst : E → V) (ports : R → Fin 3 → V)
    (charge : E ⊕ (R × Fin 3) → ℤ)
    (neutral : ∀ e, charge (.inl e) = 0)
    (constant : ∀ r i, charge (.inr (r,i)) = charge (.inr (r,0))) (v : V) :
    chargeDivergence (expandedGraph src dst ports) charge v = 0 := by
  simp only [chargeDivergence_eq_sub, Fintype.sum_sum_type, expandedGraph,
    Sum.elim_inl, Sum.elim_inr, neutral, ite_self, Finset.sum_const_zero, zero_add,
    Fintype.sum_prod_type]
  have cycle (r : R) :
      (∑ i : Fin 3, if ports r i = v then charge (.inr (r,i)) else 0) =
      ∑ i : Fin 3, if ports r (finRotate 3 i) = v then charge (.inr (r,i)) else 0 := by
    symm
    apply Fintype.sum_equiv (finRotate 3)
    intro i
    simp only [constant]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl (fun r _ => cycle r))

namespace Code

variable {a b t : ℕ} (g : Code) (valid : g.Valid b t)

/-- The label of a binary occurrence. -/
def binaryOccurrenceLabel (e : Fin g.binary.length) : Fin b :=
  ⟨g.binary[e.val].2.2, (valid.1 _ (List.getElem_mem e.isLt)).2.2⟩

/-- The label of a triangle occurrence. -/
def triangleOccurrenceLabel (w : Fin g.triangles.length) : Fin t :=
  ⟨triangleLabel g.triangles[w.val], (valid.2 _ (List.getElem_mem w.isLt)).2⟩

/-- Labels on the expanded edges, with the ternary sides indexed by
their literal cyclic incidence. -/
def expandedOccurrenceLabel (label : Fin b → Fin a) (sides : Fin t → Fin 3 → Fin a) :
    IncidenceEdge (Fin g.binary.length) (Fin g.triangles.length) → Fin a :=
  Sum.elim (label ∘ g.binaryOccurrenceLabel valid) (fun p => sides (g.triangleOccurrenceLabel valid p.1) p.2)

/-- If binary labels have zero charge and the three sides of each triangle carry equal charge, the
    expanded two-terminal graph has zero charge divergence at every vertex. -/
theorem expandedTwoTerminal_zeroCharge (label : Fin b → Fin a) (sides : Fin t → Fin 3 → Fin a)
    (pin : Bool ↪ Fin g.vertices)
    (charge : Fin a → ℤ) (neutral : ∀ l, charge (label l) = 0)
    (constant : ∀ l i, charge (sides l i) = charge (sides l 0))
    (v : Bool ⊕ {v : Fin g.vertices // v ∉ Set.range pin}) :
    chargeDivergence (expandedTwoTerminal (g.src valid) (g.dst valid) (g.ports valid) pin)
      (charge ∘ g.expandedOccurrenceLabel valid label sides) v = 0 := by
  let G := expandedGraph (g.src valid) (g.dst valid) (g.ports valid)
  let compare := G.reindexEquiv (orderedPortVertexEquiv pin).symm (Equiv.refl _)
  obtain ⟨u, rfl⟩ := compare.vertex.surjective v
  let tally := charge ∘ g.expandedOccurrenceLabel valid label sides
  change chargeDivergence (G.reindex (orderedPortVertexEquiv pin).symm (Equiv.refl _))
    tally (compare.vertex u) = 0
  rw [chargeDivergence_incidenceEquiv compare tally tally (fun _ => rfl)]
  exact chargeDivergence_expandedGraph _ _ _ tally
    (fun e => neutral (g.binaryOccurrenceLabel valid e))
    (fun r i => constant (g.triangleOccurrenceLabel valid r) i) u

variable {C K : Type} [Fintype C] [CommSemiring K]

/-- The pinned value of a mixed code with cycle tables on its triangles equals the coloured
    signature of the expanded two-terminal graph. -/
theorem pinnedValue_eq_expandedSignature
    (label : Fin b → Fin a) (sides : Fin t → Fin 3 → Fin a) (M : Fin a → Matrix C C K)
    (pin : Bool ↪ Fin g.vertices) (x y : C) :
    g.pinnedValue (M ∘ label) (cycleTable M sides) pin (pairPins x y) =
      TwoTerminal.coloredSignature
        (expandedTwoTerminal (g.src valid) (g.dst valid) (g.ports valid) pin)
        (M ∘ g.expandedOccurrenceLabel valid label sides) (fun _ => 1) x y := by
  let G := expandedGraph (g.src valid) (g.dst valid) (g.ports valid)
  let W := M ∘ g.expandedOccurrenceLabel valid label sides
  let order := (orderedPortVertexEquiv pin).symm
  have exactValue : g.pinnedValue (M ∘ label) (cycleTable M sides) pin (pairPins x y) =
      pinnedPlaneGraphValue G W pin (pairPins x y) := by
    unfold pinnedValue pinnedPlaneGraphValue
    apply Finset.sum_congr rfl
    intro σ _
    have binary :
        (g.binary.map (binaryValue g.vertices b (M ∘ label) σ)).prod =
          ∏ i : Fin g.binary.length, M (label (g.binaryOccurrenceLabel valid i))
            (σ (g.src valid i)) (σ (g.dst valid i)) := by
      conv_lhs => rw [← List.ofFn_getElem (xs := g.binary), List.map_ofFn, List.prod_ofFn]
      apply Finset.prod_congr rfl
      intro i _
      exact dite_eq_left (valid.1 _ (List.getElem_mem i.isLt))
    have triangle :
        (g.triangles.map (triangleValue g.vertices (cycleTable M sides) σ)).prod =
          ∏ r : Fin g.triangles.length, ∏ i : Fin 3,
            M (sides (g.triangleOccurrenceLabel valid r) i)
              (σ (g.ports valid r i)) (σ (g.ports valid r (finRotate 3 i))) := by
      conv_lhs => rw [← List.ofFn_getElem (xs := g.triangles), List.map_ofFn, List.prod_ofFn]
      apply Finset.prod_congr rfl
      intro r _
      exact dite_eq_left (valid.2 _ (List.getElem_mem r.isLt))
    simp only [binary, triangle, Fintype.prod_sum_type, Fintype.prod_prod_type,
      W, Function.comp_apply, expandedOccurrenceLabel, G, expandedGraph, Sum.elim_inl, Sum.elim_inr]
  rw [exactValue, pinnedPlaneGraphValue_reindex G W pin (pairPins x y) order]
  have terminals : order ∘ (pin : Bool → Fin g.vertices) = Sum.inl := by
    funext i
    exact (orderedPortVertexEquiv pin).symm_apply_apply (.inl i)
  rw [terminals]
  exact pinnedPlaneGraphValue_pair_eq_coloredSignature _ _ _ _

end Code

end SymPlGH.MixedTriangles
