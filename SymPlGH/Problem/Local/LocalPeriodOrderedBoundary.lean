module

public import SymPlGH.Problem.Local.LocalPeriodOpenGraph
public import SymPlGH.Problem.BoundaryRibbon

/-!
# Period completion with an ordered plane boundary

A boundary cut is witnessed by a half-plane drawing with its terminals
in increasing order on the axis. Replication retains every original
vertex position in such a drawing. The interior congruence solution
therefore preserves the boundary tensor and the same ordered ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Algorithm.Pfaffian
open unitInterval

/-- A strict upper-half-plane realization of the ordered boundary
left after a cut outside the terminals. -/
def PlaneInput.HasOrderedBoundary (input : PlaneInput) {n : ℕ}
    (ports : Fin n ↪ Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) : Prop :=
  ∃ d : PlanarHom.MultiGraph.PlaneDrawing
      (toPlanarHomGraph (input.val.toGraph (Classical.choose input.property))),
    (∀ v, 0 ≤ (d.point v).2) ∧
    (∀ e t, PlanarHom.MultiGraph.Inside t → 0 < (d.curve e t).2) ∧
    (∀ i, (d.point (ports i)).2 = 0) ∧ StrictMono (fun i => (d.point (ports i)).1)

/-- Replicating edge occurrences keeps the boundary ordered. -/
theorem PlaneInput.HasOrderedBoundary.replicateEdgeOccurrences (input : PlaneInput) {n : ℕ}
    {ports : Fin n ↪ Fin input.val.leftVertices ⊕ Fin input.val.rightVertices}
    (boundary : input.HasOrderedBoundary ports) (count : Fin input.val.edges.length → ℕ) :
    (input.replicateEdgeOccurrences count).HasOrderedBoundary ports := by
  obtain ⟨d, height, inside, portsOnAxis, order⟩ := boundary
  obtain ⟨out, same, strict⟩ := d.exists_replicateDrawing_upperHalfPlane height inside count
  let relabel := input.val.replicatedIncidenceEquiv (Classical.choose input.property) count
  let drawing := out.transport relabel
  have keep : drawing.point = d.point := same
  exact ⟨drawing, fun v => by rw [keep]; exact height v,
    fun e t ht => strict (relabel.edge.symm e) t ht, fun i => by rw [keep]; exact portsOnAxis i,
    by rw [keep]; exact order⟩

variable {l r : ℕ} {P : Presentation l r}

/-- When every component touches the ordered boundary, the stronger
local residue law is realized at the same ports. The same copy counts
give exact equality at every boundary assignment. -/
theorem exists_ordered_periodCompletion (R : ResiduePalette P) (period : ℕ)
    (input : FieldedInput P) {n : ℕ}
    (ports : Fin n ↪ Fin input.graph.val.leftVertices ⊕ Fin input.graph.val.rightVertices)
    (drawing : input.graph.HasOrderedBoundary ports)
    (periodic : ∀ x y, P.block x y ^ period = 1)
    (law : (R.phaseLoosened period).LawOffBoundary input (Set.range ports))
    (reachesBoundary : ∀ v, ∃ terminal ∈ Set.range ports, Relation.EqvGen
      (EndpointStep
        (input.graph.val.toGraph (Classical.choose input.graph.property)).src
        (input.graph.val.toGraph (Classical.choose input.graph.property)).dst) v terminal) :
    ∃ extra : Fin input.graph.val.edges.length → ℕ,
      (∀ e, extra e < (reducedShoreOrder R.leftOrder period).lcm (reducedShoreOrder R.rightOrder period)) ∧
      let out := input.replicateEdgeOccurrences (fun e => 1 + period * extra e)
      out.graph.HasOrderedBoundary ports ∧ R.LawOffBoundary out (Set.range ports) ∧
      ∀ leftPin rightPin, out.pinnedValue leftPin rightPin = input.pinnedValue leftPin rightPin := by
  obtain ⟨extra, bound, completed⟩ := exists_periodReplicate_lawOffBoundary R period input
    (Set.range ports) law reachesBoundary
  exact ⟨extra, bound, drawing.replicateEdgeOccurrences input.graph _,
    completed, pinnedValue_periodicReplicateEdgeOccurrences input period periodic extra⟩

end SymPlGH.TwoSorted
