module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerValue
public import SymPlGH.Paper.Witnesses.OrdinaryEulerPathsProgram
public import SymPlGH.Hardness.Ordinary.CableFieldPair

/-!
# Free vertices of odd degree, and even degrees after the paths

Ordinary sheets with all odd moments zero, for Theorem 48.2.

* `pinnedValue_eq_zero_of_freeOdd`: a free vertex of odd degree gives the pinned value zero,
  since its class weight is an odd moment of the lift.
* `even_pathInput`: when every free vertex has even degree, the number of pins of odd degree is
  even (handshake), and after the paths through the odd pins every vertex has even degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.ProjectingSpider
open scoped BigOperators Matrix

variable {q : ℕ}

namespace PinnedFaceInput

/-- The degree of the code graph is its selected degree over all edges. -/
theorem codeDegree_eq_selectedDegree (input : PinnedFaceInput q) (v : Fin input.graph.vertices) :
    (codeGraph input.graph input.valid).degree v =
      (codeGraph input.graph input.valid).selectedDegree Finset.univ v := by
  classical
  unfold PlanarHom.MultiGraph.selectedDegree PlanarHom.MultiGraph.degree
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]

/-- The degree of the code graph is the degree of the statement graph. -/
theorem codeDegree_eq_degree (input : PinnedFaceInput q) (v : Fin input.graph.vertices) :
    (codeGraph input.graph input.valid).degree v =
      PlanarCounting.Statement.MultiGraph.degree (input.graph.toGraph input.valid) v := by
  rw [codeDegree_eq_selectedDegree]
  unfold PlanarHom.MultiGraph.selectedDegree PlanarCounting.Statement.MultiGraph.degree
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
  rfl

/-- A free vertex has class weight the moment of its degree. -/
theorem classPinWeight_free (P : Presentation q) (L : OrdLift P) (input : PinnedFaceInput q)
    (v : Fin input.graph.vertices) (hv : input.pinOf v = none) (a : Fin L.order) :
    classPinWeight P L input v a =
      liftMoment L a (PlanarCounting.Statement.MultiGraph.degree
          (input.graph.toGraph input.valid) v) := by
  unfold classPinWeight liftMoment pinWeight
  simp [hv]

/-- **A free vertex of odd degree gives the pinned value zero** when all odd moments of the lift
vanish. -/
theorem pinnedValue_eq_zero_of_freeOdd (P : Presentation q) (L : OrdLift P)
    (odd : OddMomentsVanish L)
    (input : PinnedFaceInput q) (v : Fin input.graph.vertices) (hv : input.pinOf v = none)
    (hodd : Odd ((codeGraph input.graph input.valid).degree v)) : pinnedValue P input = 0 := by
  by_cases hc : input.Consistent
  · apply P.field.complexEmbedding.injective
    rw [pinnedValue_classSum P L input hc, map_zero]
    rw [Finset.sum_eq_zero, mul_zero]
    intro c _
    rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
    rw [classPinWeight_free P L input v hv, odd]
    rwa [← codeDegree_eq_degree]
  · exact pinnedValue_eq_zero P input hc

theorem pinOf_eq_none_iff_not_mem (input : PinnedFaceInput q) (v : Fin input.graph.vertices) :
    input.pinOf v = none ↔ v ∉ input.pinnedVertices := by
  rw [pinOf_eq_none, mem_pinnedVertices]
  constructor
  · rintro h ⟨c, hc⟩
    exact h _ hc rfl
  · intro h p hp hpv
    exact h ⟨p.2, by rw [← hpv]; exact hp⟩

/-- When every free vertex has even degree, the pins of odd degree are even in number. -/
theorem oddPins_even (input : PinnedFaceInput q)
    (free : ∀ v, input.pinOf v = none → ¬ Odd ((codeGraph input.graph input.valid).degree v)) :
    ((List.range input.sortedPins.length).filter fun i => oddMarks input (input.pinAt i)).length
      % 2 = 0 := by
  classical
  have h1 : ((List.range input.sortedPins.length).filter fun i => oddMarks input
      (input.pinAt i)).length =
      (input.sortedPins.filter (oddMarks input)).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
      show (List.range input.sortedPins.length).countP (fun i => oddMarks input (input.pinAt i)) =
        ((List.range input.sortedPins.length).map input.pinAt).countP (oddMarks input) by
          rw [List.countP_map]; rfl,
      range_map_pinAt _ le_rfl, List.take_length]
  have h2 : (input.sortedPins.filter (oddMarks input)).length =
      (Finset.univ.filter fun v => Odd ((codeGraph input.graph input.valid).degree v)).card := by
    rw [← List.toFinset_card_of_nodup (input.sortedPins_nodup.filter _)]
    congr 1
    ext v
    simp only [List.toFinset_filter, Finset.mem_filter, List.mem_toFinset, Finset.mem_univ,
        true_and,
      oddMarks, decide_eq_true_eq, mem_sortedPins]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hn
      exact free v ((pinOf_eq_none_iff_not_mem input v).mpr hn) h
  rw [h1, h2]
  exact Nat.even_iff.mp (even_card_odd_degree _)

/-- **Every vertex has even degree after the paths** through the odd pins, when every free
vertex has even degree. -/
theorem even_pathInput (input : PinnedFaceInput q)
    (free : ∀ v, input.pinOf v = none → ¬ Odd ((codeGraph input.graph input.valid).degree v)) :
    ∀ v, Even ((codeGraph (input.pathInput (oddMarks input)).graph
      (input.pathInput (oddMarks input)).valid).selectedDegree Finset.univ v) := by
  intro v
  rw [← codeDegree_eq_selectedDegree]
  by_cases hv : v ∈ input.pinnedVertices
  · exact input.even_degree_pathInput (input.oddPins_even free) v hv
  · change Even ((G (input.pathInput (oddMarks input))).degree v)
    rw [input.degree_pathInput_of_not_pinned _ v hv]
    exact Nat.not_odd_iff_even.mp (free v ((pinOf_eq_none_iff_not_mem input v).mpr hv))

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
