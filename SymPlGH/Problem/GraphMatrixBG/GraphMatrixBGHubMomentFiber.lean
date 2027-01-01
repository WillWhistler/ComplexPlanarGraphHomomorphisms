module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubMomentSelection
public import Mathlib.Tactic

/-!
# Actual moment fibre for the unpinned BG hub graph

The three selected marker values are evaluated on the literal
assignment type of the two-hub graph. This file relates that fibre
to the class-refinement coefficient, keeping every ordered hub
colour and every source edge occurrence.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The actual coefficient at the three selected physical bases. -/
noncomputable def BGHubClassChart.selectedMomentWeight
    {d n : ℕ} (chart : BGHubClassChart d)
    (edges : List (Fin n × Fin n)) (k : ℕ) : ℚ :=
  ∑ config :
      (Fin n → Fin d) × (Fin d × Fin d),
    if chart.hubMomentFirst config = chart.s ∧
        chart.hubMomentSecond config = chart.s ^ n ∧
        chart.hubMomentThird config = chart.s ^ k then
      edgeWeight chart.B edges config.1
    else 0

private theorem selectedPair_sum_eq_spinFibers
    {d n : ℕ} (chart : BGHubClassChart d)
    (p q : Fin d) (hpq : chart.B p q = chart.s)
    (edges : List (Fin n × Fin n)) (k : ℕ) :
    (∑ assignment ∈
        (Finset.univ : Finset (Fin n → Fin d)).filter
          (fun assignment =>
            (∀ v, chart.B (assignment v) p = 1 ∨
              chart.B (assignment v) q = 1) ∧
            chart.secondClassCount p assignment = k),
      edgeWeight chart.B edges assignment) =
    ∑ spinWord ∈ (Finset.univ.filter
        fun spinWord : Fin n → Fin 2 =>
          chart.spinOneCount spinWord = k),
      ∑ assignment ∈
        (Finset.univ.filter
          (chart.AssignmentFitsSpin p q spinWord)),
        edgeWeight chart.B edges assignment := by
  classical
  let sourceSet : Finset (Fin n → Fin d) :=
    Finset.univ.filter
      (fun assignment =>
        (∀ v, chart.B (assignment v) p = 1 ∨
          chart.B (assignment v) q = 1) ∧
        chart.secondClassCount p assignment = k)
  let spinSet : Finset (Fin n → Fin 2) :=
    Finset.univ.filter
      (fun spinWord => chart.spinOneCount spinWord = k)
  let spinMap : (Fin n → Fin d) → (Fin n → Fin 2) :=
    fun assignment v => chart.spin p (assignment v)
  have hmaps : ∀ assignment ∈ sourceSet,
      spinMap assignment ∈ spinSet := by
    intro assignment ha
    have hk := (Finset.mem_filter.mp ha).2.2
    simp only [spinSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact (chart.spinOneCount_eq_secondClassCount p assignment).trans hk
  have hgroup := Finset.sum_fiberwise_of_maps_to
    hmaps (fun assignment => edgeWeight chart.B edges assignment)
  change (∑ assignment ∈ sourceSet,
      edgeWeight chart.B edges assignment) =
    ∑ spinWord ∈ spinSet,
      ∑ assignment ∈
        (Finset.univ : Finset (Fin n → Fin d)).filter
          (chart.AssignmentFitsSpin p q spinWord),
        edgeWeight chart.B edges assignment
  rw [← hgroup]
  apply Finset.sum_congr rfl
  intro spinWord hspin
  have hk := (Finset.mem_filter.mp hspin).2
  have hsets : (sourceSet.filter fun assignment =>
      spinMap assignment = spinWord) =
    (Finset.univ : Finset (Fin n → Fin d)).filter
      (chart.AssignmentFitsSpin p q spinWord) := by
    ext assignment
    simp only [sourceSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [chart.assignmentFitsSpin_iff p q hpq]
    constructor
    · rintro ⟨⟨hall, hcount⟩, hspinEq⟩
      exact ⟨hall, hspinEq⟩
    · rintro ⟨hall, hspinEq⟩
      refine ⟨⟨hall, ?_⟩, hspinEq⟩
      calc
        chart.secondClassCount p assignment =
            chart.spinOneCount (spinMap assignment) :=
          (chart.spinOneCount_eq_secondClassCount p assignment).symm
        _ = chart.spinOneCount spinWord :=
          congrArg chart.spinOneCount hspinEq
        _ = k := hk
  rw [hsets]

/-- The physically selected three-moment coefficient equals the
W(k)-weighted two-spin coefficient proved in the class-fibre module. -/
theorem BGHubClassChart.selectedMomentWeight_eq_classCoefficient
    {d n : ℕ} (chart : BGHubClassChart d)
    (edges : List (Fin n × Fin n)) (k : ℕ) :
    chart.selectedMomentWeight edges k =
      chart.selectedClassCoefficient edges k := by
  classical
  unfold BGHubClassChart.selectedMomentWeight
    BGHubClassChart.selectedClassCoefficient
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [chart.momentNodes_selected_iff]
  calc
    _ = ∑ pair ∈ chart.hubPairSet,
        ∑ assignment ∈
          (Finset.univ : Finset (Fin n → Fin d)).filter
            (fun assignment =>
              (∀ v, chart.B (assignment v) pair.1 = 1 ∨
                chart.B (assignment v) pair.2 = 1) ∧
              chart.secondClassCount pair.1 assignment = k),
          edgeWeight chart.B edges assignment := by
        simp only [BGHubClassChart.hubPairSet,
          Finset.sum_filter]
        simp_rw [ite_and]
        simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro pair hpair
      exact selectedPair_sum_eq_spinFibers chart
        pair.1 pair.2 (Finset.mem_filter.mp hpair).2
        edges k

/-- The coefficient actually isolated from the three graph moments
is a positive known scalar times the kth two-spin contribution. -/
theorem BGHubClassChart.selectedMomentWeight_eq_multiplicity_mul_fiber
    {d n : ℕ} (chart : BGHubClassChart d)
    (edges : List (Fin n × Fin n)) (k : ℕ) :
    chart.selectedMomentWeight edges k =
      chart.hubMultiplicity n k *
        chart.twoSpinFiber edges k := by
  rw [chart.selectedMomentWeight_eq_classCoefficient,
    chart.selectedClassCoefficient_eq_multiplicity_mul_fiber]

end SymPlGH.Problem.GraphMatrix
