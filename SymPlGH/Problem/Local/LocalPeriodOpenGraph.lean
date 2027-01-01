module

public import SymPlGH.Problem.Local.LocalPeriodBalanced
public import SymPlGH.Problem.Local.LocalPeriodFreeRoot

/-!
# Period completion away from terminal sites

The interior vertices obey the residue law. Marked boundary sites
retain their colours and have free degrees. A component containing a
boundary site can absorb its balance there. The boundary value is the
pinned partition sum, with the original marks and colour pins kept.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r}

/-- The residue law holds at every vertex off the boundary. -/
def ResiduePalette.LawOffBoundary (R : ResiduePalette P) (input : FieldedInput P)
    (boundary : Set (Fin input.graph.val.leftVertices ⊕ Fin input.graph.val.rightVertices)) : Prop :=
  (∀ v, Sum.inl v ∉ boundary → ((input.leftMarks v).map R.left_grade).sum % R.leftOrder =
    input.graph.val.leftDegree v % R.leftOrder) ∧
  (∀ v, Sum.inr v ∉ boundary → ((input.rightMarks v).map R.right_grade).sum % R.rightOrder =
    input.graph.val.rightDegree v % R.rightOrder)

/-- A local interior law can be strengthened at every interior vertex
when each component has a terminal. The counts are bounded by the lcm of the reduced orders. -/
theorem exists_periodReplicate_lawOffBoundary (R : ResiduePalette P) (period : ℕ)
    (input : FieldedInput P)
    (boundary : Set (Fin input.graph.val.leftVertices ⊕ Fin input.graph.val.rightVertices))
    (law : (R.phaseLoosened period).LawOffBoundary input boundary)
    (reachesBoundary : ∀ v, ∃ terminal ∈ boundary, Relation.EqvGen
      (EndpointStep
        (input.graph.val.toGraph (Classical.choose input.graph.property)).src
        (input.graph.val.toGraph (Classical.choose input.graph.property)).dst) v terminal) :
    ∃ extra : Fin input.graph.val.edges.length → ℕ,
      (∀ e, extra e < (reducedShoreOrder R.leftOrder period).lcm
        (reducedShoreOrder R.rightOrder period)) ∧
      R.LawOffBoundary (input.replicateEdgeOccurrences (fun e => 1 + period * extra e)) boundary := by
  let g := input.graph.val
  let m := reducedShoreOrder R.leftOrder period
  let n := reducedShoreOrder R.rightOrder period
  obtain ⟨word, lengthWord, bound, left, right⟩ := g.exists_bounded_incidence_off_boundary
    (Classical.choose input.graph.property) m n
    (reducedShoreOrder_pos _ _ R.leftPositive) (reducedShoreOrder_pos _ _ R.rightPositive)
    boundary reachesBoundary (input.leftPeriodDemand R period) (input.rightPeriodDemand R period)
  let extra (e : Fin g.edges.length) := word[e.val]?.getD 0
  refine ⟨extra, ?_, ?_, ?_⟩
  · intro e
    have h : e.val < word.length := by
      rw [lengthWord]
      exact e.isLt
    unfold extra
    rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact bound _ (List.getElem_mem h)
  · intro v inner
    change Fin g.leftVertices at v
    have allowed := R.phaseLoosened_leftDifference_dvd_at period input v (law.1 v inner)
    change ((input.leftMarks v).map R.left_grade).sum % R.leftOrder =
      (g.replicateEdgeOccurrences (fun e => 1 + period * extra e)).leftDegree v % R.leftOrder
    rw [g.leftDegree_periodicReplicate]
    apply degree_law_of_solved_periodDemand R.leftOrder period R.leftPositive _ _ _ allowed
    rw [← g.leftResidueIncidence_cast]
    exact left v inner
  · intro v inner
    change Fin g.rightVertices at v
    have allowed := R.phaseLoosened_rightDifference_dvd_at period input v (law.2 v inner)
    change ((input.rightMarks v).map R.right_grade).sum % R.rightOrder =
      (g.replicateEdgeOccurrences (fun e => 1 + period * extra e)).rightDegree v % R.rightOrder
    rw [g.rightDegree_periodicReplicate]
    apply degree_law_of_solved_periodDemand R.rightOrder period R.rightPositive _ _ _ allowed
    rw [← g.rightResidueIncidence_cast]
    exact right v inner

/-- The weight of the marks of a vertex at its pinned colour. -/
def pinnedMarkWeight {V F K : Type*} [DecidableEq V] [MulZeroOneClass K]
    (read : F → V → K) (marks : List F) (pin : Option V) (colour : V) : K :=
  if ∀ a ∈ pin, colour = a then (marks.map (fun mark => read mark colour)).prod else 0

/-- The open value at a boundary assignment. A colour pin is a
Kronecker factor at the corresponding numbered vertex. -/
def FieldedInput.pinnedValue (input : FieldedInput P)
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)) : P.field.K :=
  weightedEdgeTableValue input.graph.val (Classical.choose input.graph.property)
    (fun _ => P.block)
    (fun v => pinnedMarkWeight P.leftFields.get (input.leftMarks v) (leftPin v))
    (fun v => pinnedMarkWeight P.rightFields.get (input.rightMarks v) (rightPin v))

/-- With no marked fields, each pin supplies its ordinary equality
indicator and every unpinned vertex has weight one. -/
theorem noFieldsInput_pinnedValue_eq_weightedEdgeTableValue
    (P : Presentation l r) (g : PlaneInput)
    (leftPin : Fin g.val.leftVertices → Option (Fin l))
    (rightPin : Fin g.val.rightVertices → Option (Fin r)) :
    (noFieldsInput P g).pinnedValue leftPin rightPin =
      weightedEdgeTableValue g.val (Classical.choose g.property) (fun _ => P.block)
        (fun v x => match leftPin v with | none => 1 | some a => if x = a then 1 else 0)
        (fun v x => match rightPin v with | none => 1 | some a => if x = a then 1 else 0) := by
  unfold FieldedInput.pinnedValue
  congr 1
  · funext v x
    cases leftPin v <;> simp [pinnedMarkWeight, noFieldsInput]
  · funext v x
    cases rightPin v <;> simp [pinnedMarkWeight, noFieldsInput]

/-- Full-period replication retains the tensor at every pin assignment.
The graph and its copy counts can be chosen independently of the pins. -/
theorem pinnedValue_periodicReplicateEdgeOccurrences
    (input : FieldedInput P) (period : ℕ) (periodic : ∀ x y, P.block x y ^ period = 1)
    (extra : Fin input.graph.val.edges.length → ℕ)
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)) :
    (input.replicateEdgeOccurrences (fun e => 1 + period * extra e)).pinnedValue leftPin rightPin =
      input.pinnedValue leftPin rightPin := by
  exact (weightedEdgeTableValue_replicateEdgeOccurrences input.graph
    (fun e => 1 + period * extra e) P.block
    (fun v => pinnedMarkWeight P.leftFields.get (input.leftMarks v) (leftPin v))
    (fun v => pinnedMarkWeight P.rightFields.get (input.rightMarks v) (rightPin v))).trans
      (by simp only [FieldedInput.pinnedValue, pow_add, pow_mul, periodic, pow_one, one_pow, mul_one])

end SymPlGH.TwoSorted
