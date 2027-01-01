module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubClassFilter
public import Mathlib.Data.Fintype.BigOperators

/-!
# Multiplicity of the two hub row classes

A fixed two-spin assignment has independent choices of actual matrix
colors at each old vertex. The two classes are the unit-entry columns
of an ordered hub pair. This module counts those choices exactly.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Cardinality of pointwise-constrained finite functions, expressed
using only the original full-function type. -/
theorem card_pi_filter {n d : ℕ}
    (predicate : Fin n → Fin d → Prop) :
    ((Finset.univ : Finset (Fin n → Fin d)).filter
      (fun assignment => ∀ v, predicate v (assignment v))).card =
      ∏ v : Fin n,
        ((Finset.univ : Finset (Fin d)).filter
          (predicate v)).card := by
  classical
  let e :
      {assignment : Fin n → Fin d //
        ∀ v, predicate v (assignment v)} ≃
        ∀ v : Fin n, {x : Fin d // predicate v x} :=
    Equiv.subtypePiEquivPi
  calc
    _ = Fintype.card
        {assignment : Fin n → Fin d //
          ∀ v, predicate v (assignment v)} :=
      (Fintype.card_subtype
        (fun assignment : Fin n → Fin d =>
          ∀ v, predicate v (assignment v))).symm
    _ = Fintype.card
        (∀ v : Fin n, {x : Fin d // predicate v x}) :=
      Fintype.card_congr e
    _ = ∏ v : Fin n,
        Fintype.card {x : Fin d // predicate v x} := by
      rw [Fintype.card_pi]
    _ = ∏ v : Fin n,
        ((Finset.univ : Finset (Fin d)).filter
          (predicate v)).card := by
      apply Finset.prod_congr rfl
      intro v _
      exact Fintype.card_subtype (predicate v)

/-- The exact pointwise class membership for a fixed two-spin word. -/
def BGHubClassChart.AssignmentFitsSpin {d n : ℕ}
    (chart : BGHubClassChart d) (p q : Fin d)
    (spinWord : Fin n → Fin 2)
    (assignment : Fin n → Fin d) : Prop :=
  ∀ v, (spinWord v = 0 → chart.B (assignment v) p = 1) ∧
    (spinWord v ≠ 0 → chart.B (assignment v) q = 1)

/-- The first class supplies every zero spin and the second class
supplies every one spin, counted with actual palette multiplicities. -/
theorem BGHubClassChart.assignmentFitsSpin_card
    {d n : ℕ} (chart : BGHubClassChart d)
    (p q : Fin d) (spinWord : Fin n → Fin 2) :
    ((Finset.univ : Finset (Fin n → Fin d)).filter
      (chart.AssignmentFitsSpin p q spinWord)).card =
      (chart.classCard p) ^
        ((Finset.univ.filter
          fun v : Fin n => spinWord v = 0).card) *
      (chart.classCard q) ^
        ((Finset.univ.filter
          fun v : Fin n => spinWord v ≠ 0).card) := by
  classical
  let predicate : Fin n → Fin d → Prop :=
    fun v x =>
      (spinWord v = 0 → chart.B x p = 1) ∧
      (spinWord v ≠ 0 → chart.B x q = 1)
  have hcard := card_pi_filter predicate
  calc
    _ = ((Finset.univ : Finset (Fin n → Fin d)).filter
          (fun assignment => ∀ v, predicate v (assignment v))).card := by
      congr 1
      ext assignment
      simp [BGHubClassChart.AssignmentFitsSpin, predicate]
    _ = ∏ v : Fin n,
        ((Finset.univ : Finset (Fin d)).filter
          (predicate v)).card := by
      convert hcard using 1
      · congr 1
        ext assignment
        simp
      · apply Finset.prod_congr rfl
        intro v _
        congr 1
        ext x
        simp
    _ = ∏ v : Fin n,
        if spinWord v = 0 then chart.classCard p
          else chart.classCard q := by
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : spinWord v = 0 <;>
        simp [hv, predicate, classCard]
    _ = _ := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const]

/-- The spin vanishes exactly in the zero class. -/
theorem BGHubClassChart.spin_eq_zero_iff {d : ℕ}
    (chart : BGHubClassChart d) (p x : Fin d) :
    chart.spin p x = 0 ↔ chart.B x p = 1 := by
  simp [BGHubClassChart.spin]

/-- A pointwise class assignment has the exact named spin word, and
the two hub classes cover every old vertex. -/
theorem BGHubClassChart.assignmentFitsSpin_iff
    {d n : ℕ} (chart : BGHubClassChart d)
    (p q : Fin d) (hpq : chart.B p q = chart.s)
    (spinWord : Fin n → Fin 2)
    (assignment : Fin n → Fin d) :
    chart.AssignmentFitsSpin p q spinWord assignment ↔
      (∀ v, chart.B (assignment v) p = 1 ∨
        chart.B (assignment v) q = 1) ∧
      (fun v => chart.spin p (assignment v)) = spinWord := by
  constructor
  · intro hfit
    constructor
    · intro v
      by_cases hzero : spinWord v = 0
      · exact Or.inl ((hfit v).1 hzero)
      · exact Or.inr ((hfit v).2 hzero)
    · funext v
      by_cases hzero : spinWord v = 0
      · have hxp := (hfit v).1 hzero
        simp [hzero, BGHubClassChart.spin, hxp]
      · have hxq := (hfit v).2 hzero
        have hxp : chart.B (assignment v) p ≠ 1 := by
          intro hx
          exact chart.unitClasses_disjoint p q
            (assignment v) hpq ⟨hx, hxq⟩
        rw [Fin.eq_one_of_ne_zero (spinWord v) hzero]
        simp [BGHubClassChart.spin, hxp]
  · rintro ⟨hall, hspin⟩
    intro v
    constructor
    · intro hzero
      have hs := congrFun hspin v
      rw [hzero] at hs
      exact (chart.spin_eq_zero_iff p (assignment v)).mp hs
    · intro hnonzero
      have hxp : chart.B (assignment v) p ≠ 1 := by
        intro hx
        have hs := congrFun hspin v
        have hspinZero :=
          (chart.spin_eq_zero_iff p (assignment v)).mpr hx
        rw [hspinZero] at hs
        exact hnonzero hs.symm
      exact (hall v).resolve_left hxp

/-- For one fixed spin word, the actual old-edge weight is constant
throughout its class-assignment fiber. -/
theorem BGHubClassChart.edgeWeight_of_fitsSpin
    {d n : ℕ} (chart : BGHubClassChart d)
    (p q : Fin d) (hpq : chart.B p q = chart.s)
    (edges : List (Fin n × Fin n))
    (spinWord : Fin n → Fin 2)
    (assignment : Fin n → Fin d)
    (hfit : chart.AssignmentFitsSpin p q spinWord assignment) :
    edgeWeight chart.B edges assignment =
      edgeWeight (fun a b : Fin 2 =>
        if a = b then (1 : ℚ) else chart.s)
        edges spinWord := by
  obtain ⟨hall, hspin⟩ :=
    (chart.assignmentFitsSpin_iff p q hpq spinWord assignment).mp hfit
  rw [chart.edgeWeight_eq_twoSpin p q hpq
    edges assignment hall, hspin]

/-- The zero-spin count is the complement of the second-class count
in the original `n` old vertices. -/
theorem zeroSpinCount_eq_sub {n : ℕ}
    (spinWord : Fin n → Fin 2) :
    ((Finset.univ.filter fun v : Fin n =>
      spinWord v = 0).card) =
      n - ((Finset.univ.filter fun v : Fin n =>
        spinWord v ≠ 0).card) := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)))
    (fun v : Fin n => spinWord v = 0)
  have hsum :
      ((Finset.univ.filter fun v : Fin n => spinWord v = 0).card) +
        ((Finset.univ.filter fun v : Fin n =>
          spinWord v ≠ 0).card) = n := by
    simpa using h
  omega

/-- The original color multiplicity of a fixed spin word, in the
`n-k` and `k` form used by the paid hub recovery. -/
theorem BGHubClassChart.assignmentFitsSpin_card_sub
    {d n : ℕ} (chart : BGHubClassChart d)
    (p q : Fin d) (spinWord : Fin n → Fin 2) :
    ((Finset.univ : Finset (Fin n → Fin d)).filter
      (chart.AssignmentFitsSpin p q spinWord)).card =
      (chart.classCard p) ^
        (n - ((Finset.univ.filter fun v : Fin n =>
          spinWord v ≠ 0).card)) *
      (chart.classCard q) ^
        ((Finset.univ.filter fun v : Fin n =>
          spinWord v ≠ 0).card) := by
  rw [chart.assignmentFitsSpin_card,
    zeroSpinCount_eq_sub spinWord]

/-- A fixed spin word contributes its exact two-spin edge weight
times the number of its actual-color refinements. -/
theorem BGHubClassChart.sum_edgeWeight_fitsSpin
    {d n : ℕ} (chart : BGHubClassChart d)
    (p q : Fin d) (hpq : chart.B p q = chart.s)
    (edges : List (Fin n × Fin n))
    (spinWord : Fin n → Fin 2) :
    (∑ assignment ∈
        (Finset.univ : Finset (Fin n → Fin d)).filter
          (chart.AssignmentFitsSpin p q spinWord),
      edgeWeight chart.B edges assignment) =
      (chart.classCard p : ℚ) ^
          (n - ((Finset.univ.filter fun v : Fin n =>
            spinWord v ≠ 0).card)) *
        (chart.classCard q : ℚ) ^
          ((Finset.univ.filter fun v : Fin n =>
            spinWord v ≠ 0).card) *
      edgeWeight (fun a b : Fin 2 =>
        if a = b then (1 : ℚ) else chart.s)
        edges spinWord := by
  classical
  let fiber : Finset (Fin n → Fin d) :=
    Finset.univ.filter
      (chart.AssignmentFitsSpin p q spinWord)
  have hconst : ∀ assignment ∈ fiber,
      edgeWeight chart.B edges assignment =
      edgeWeight (fun a b : Fin 2 =>
        if a = b then (1 : ℚ) else chart.s)
        edges spinWord := by
    intro assignment ha
    exact chart.edgeWeight_of_fitsSpin p q hpq
      edges spinWord assignment (Finset.mem_filter.mp ha).2
  calc
    _ = ∑ _assignment ∈ fiber,
        edgeWeight (fun a b : Fin 2 =>
          if a = b then (1 : ℚ) else chart.s)
          edges spinWord := by
      apply Finset.sum_congr rfl
      intro assignment ha
      exact hconst assignment ha
    _ = (fiber.card : ℚ) *
        edgeWeight (fun a b : Fin 2 =>
          if a = b then (1 : ℚ) else chart.s)
          edges spinWord := by
      simp [nsmul_eq_mul]
    _ = _ := by
      rw [show fiber.card = _ from
        chart.assignmentFitsSpin_card_sub p q spinWord]
      simp [Nat.cast_mul, Nat.cast_pow, mul_assoc]

end SymPlGH.Problem.GraphMatrix
