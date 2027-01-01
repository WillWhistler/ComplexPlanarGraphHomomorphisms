module

public import SymPlGH.Problem.Local.LocalPeriodBoundaryRays
public import SymPlGH.Problem.Marked.MarkedPortComponentTable
public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# A component without terminals contributes a number (Section 42.2)

The proof that the certificate of Theorem 42.2 is exact begins: "A component without terminal contributes a number as
a factor; if the number is zero the value is zero, and otherwise the component is removed." For a plane gadget `G`,
`G.dropFree` keeps the components that contain a terminal, with the same ordered terminals, weights and degrees; the
other components form a plane graph whose value `G.freeScalar` is the factor (`tensor_dropFree`).

* `ResidueBoundaryGadget.GraphConnected`: the graph of a gadget is connected.
* `dropFree`, `freeScalar`, `tensor_dropFree`.
* `dropFree_reaches`: every vertex of `G.dropFree` is joined to a terminal.
* `dropFree_portDegree`, `dropFree_unmarkedTerminals`: the terminals keep their degrees, and their empty weight lists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarCounting.Statement SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

/-- **The graph of a gadget is connected**: any two of its vertices are joined by a walk. -/
def GraphConnected (G : ResidueBoundaryGadget R word) : Prop :=
  ∀ v w : ShoreVertices G.input.graph.val,
    Relation.EqvGen (EndpointStep (G.input.graph.val.toGraph (Classical.choose G.input.graph.property)).src
      (G.input.graph.val.toGraph (Classical.choose G.input.graph.property)).dst) v w

variable (G : ResidueBoundaryGadget R word)

/-- The vertices joined to a terminal. -/
abbrev reachSel : G.input.graph.val.ClosedSelection (Classical.choose G.input.graph.property) :=
  GraphCode.ClosedSelection.ofReachablePorts G.ports

theorem reachSel_mem (i : Fin n) : G.ports i ∈ G.reachSel.vertices :=
  GraphCode.ClosedSelection.port_mem_ofReachablePorts _ i

theorem shoreSide_vertexLift {g : GraphCode} {valid : g.Valid} (S : g.ClosedSelection valid)
    (u : ShoreVertices S.code) : shoreSide (S.vertexLift u) = shoreSide u := by
  cases u <;> rfl

theorem boundaryVertexDegree_vertexLift {g : GraphCode} {valid : g.Valid} (S : g.ClosedSelection valid)
    (u : ShoreVertices S.code) : boundaryVertexDegree S.code u = boundaryVertexDegree g (S.vertexLift u) := by
  cases u with
  | inl v => exact S.leftDegree v
  | inr v => exact S.rightDegree v

/-- **The components that contain a terminal**, with the same ordered terminals. -/
def dropFree : ResidueBoundaryGadget R word where
  input := G.input.restrictToComponents G.reachSel
  ports := G.reachSel.restrictedPorts G.ports G.reachSel_mem
  typed i := (shoreSide_vertexLift G.reachSel _).symm.trans
    ((congrArg shoreSide (GraphCode.ClosedSelection.vertexLift_restrictedPorts G.reachSel G.ports
      G.reachSel_mem i)).trans (G.typed i))
  ordered := G.reachSel.restrict_orderedBoundary G.input.graph G.ports G.reachSel_mem G.ordered
  legal := R.restrict_lawOffBoundary G.input G.reachSel G.ports G.reachSel_mem G.legal

theorem dropFree_lift (i : Fin n) : G.reachSel.vertexLift (G.dropFree.ports i) = G.ports i :=
  GraphCode.ClosedSelection.vertexLift_restrictedPorts _ _ G.reachSel_mem i

/-- **The value of the components without terminals**: a plane graph, every vertex free. -/
def freeScalar : P.field.K :=
  (G.input.restrictToComponents G.reachSel.complement).pinnedValue (fun _ => none) (fun _ => none)

theorem portState_vertexLift {C : Type} (c : Fin n → C) (u : ShoreVertices G.dropFree.input.graph.val) :
    portState G.ports c (G.reachSel.vertexLift u) = portState G.dropFree.ports c u := by
  have hiff : (∃ i, G.ports i = G.reachSel.vertexLift u) ↔ ∃ i, G.dropFree.ports i = u :=
    ⟨fun ⟨i, h⟩ => ⟨i, G.reachSel.vertexLift.injective ((G.dropFree_lift i).trans h)⟩,
     fun ⟨i, h⟩ => ⟨i, (G.dropFree_lift i).symm.trans (congrArg G.reachSel.vertexLift h)⟩⟩
  by_cases h : ∃ i, G.dropFree.ports i = u
  · have ho := hiff.mpr h
    simp only [portState, dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true ho)]
    apply congrArg some
    apply congrArg c
    apply G.dropFree.ports.injective
    exact (G.reachSel.vertexLift.injective ((G.dropFree_lift _).trans (Classical.choose_spec ho))).trans
      (Classical.choose_spec h).symm
  · have ho : ¬ ∃ i, G.ports i = G.reachSel.vertexLift u := fun hh => h (hiff.mp hh)
    simp only [portState, dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false ho)]

theorem portState_complement {C : Type} (c : Fin n → C) (v : ShoreVertices G.input.graph.val)
    (hv : v ∉ G.reachSel.vertices) : portState G.ports c v = none := by
  have h : ¬ ∃ i, G.ports i = v := fun ⟨i, hi⟩ => hv (hi ▸ G.reachSel_mem i)
  simp only [portState, dite_eq_right_of_eq_false (eq_false h)]

/-- **A component without terminal contributes a number as a factor.** -/
theorem tensor_dropFree (c : Fin n → Fin l ⊕ Fin r) : G.tensor c = G.dropFree.tensor c * G.freeScalar := by
  unfold tensor
  by_cases typed : ∀ i, shoreSide (c i) = word i
  · rw [ite_eq_left typed, ite_eq_left typed, FieldedInput.pinnedValue_componentProduct G.input G.reachSel]
    congr 1
    · congr 1
      · funext v
        exact congrArg (·.bind leftState) (G.portState_vertexLift c (.inl v))
      · funext v
        exact congrArg (·.bind rightState) (G.portState_vertexLift c (.inr v))
    · unfold freeScalar
      congr 1
      · funext v
        rw [G.portState_complement c _ (G.reachSel.complement.leftNumbering v).property]
        rfl
      · funext v
        rw [G.portState_complement c _ (G.reachSel.complement.rightNumbering v).property]
        rfl
  · rw [ite_eq_right typed, ite_eq_right typed, zero_mul]

/-- **Every vertex of `G.dropFree` is joined to a terminal.** -/
theorem dropFree_reaches (v : ShoreVertices G.dropFree.input.graph.val) :
    ∃ i, Relation.EqvGen
      (EndpointStep (G.dropFree.input.graph.val.toGraph (Classical.choose G.dropFree.input.graph.property)).src
        (G.dropFree.input.graph.val.toGraph (Classical.choose G.dropFree.input.graph.property)).dst)
      v (G.dropFree.ports i) := by
  obtain ⟨i, path⟩ := G.reachSel.vertexLift_mem v
  refine ⟨i, G.reachSel.lift_reachability ?_⟩
  rw [G.dropFree_lift i]
  exact path

/-- The terminals keep their degrees. -/
theorem dropFree_portDegree (i : Fin n) :
    boundaryVertexDegree G.dropFree.input.graph.val (G.dropFree.ports i) =
      boundaryVertexDegree G.input.graph.val (G.ports i) := by
  rw [← G.dropFree_lift i]
  exact boundaryVertexDegree_vertexLift G.reachSel _

/-- The terminals keep their empty weight lists. -/
theorem dropFree_unmarkedTerminals (hG : G.UnmarkedTerminals) : G.dropFree.UnmarkedTerminals := by
  constructor
  · rintro v ⟨i, hi⟩
    change G.input.leftMarks (G.reachSel.leftNumbering v).val = []
    apply hG.1
    refine ⟨i, ?_⟩
    rw [← G.dropFree_lift i, hi]
    rfl
  · rintro v ⟨i, hi⟩
    change G.input.rightMarks (G.reachSel.rightNumbering v).val = []
    apply hG.2
    refine ⟨i, ?_⟩
    rw [← G.dropFree_lift i, hi]
    rfl

end SymPlGH.TwoSorted.ResidueBoundaryGadget
