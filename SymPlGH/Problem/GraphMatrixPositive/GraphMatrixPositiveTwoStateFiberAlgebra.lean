module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import Mathlib.Tactic

/-!
# Degree and selected-edge fibers for a positive two-state matrix

Every edge occurrence has two ordered endpoint slots. A loop occupies
both slots at the same vertex, so its contribution to vertex degree is
two. The elementary rational factorization below uses only positivity
of the fixed three matrix entries; matrix rank is a premise of the
interpolation reduction.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The symmetric natural two-state table `[[a,b],[b,c]]`. -/
def positiveTwoStateMatrix (a b c : ℕ)
    (first second : Fin 2) : ℕ :=
  if first = 0 then
    if second = 0 then a else b
  else if second = 0 then b else c

/-- Sum over one free neighbour spin. -/
theorem positiveTwoStateMatrix_rowSum
    (a b c : ℕ) (parent : Fin 2) :
    (∑ child : Fin 2,
      positiveTwoStateMatrix a b c parent child) =
      if parent = 1 then b + c else a + b := by
  fin_cases parent <;>
    simp [positiveTwoStateMatrix, Fin.sum_univ_two]

/-- Count both endpoint incidences of each ordered edge occurrence. -/
def twoStateVertexDegree {n : ℕ}
    (edges : List (Fin n × Fin n)) (vertex : Fin n) : ℕ :=
  (edges.map fun edge =>
    (if edge.1 = vertex then 1 else 0) +
      (if edge.2 = vertex then 1 else 0)).sum

/-- Degree-weighted number of selected endpoint incidences. -/
def twoStateSelectedDegree {n : ℕ}
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin 2) : ℕ :=
  ∑ vertex : Fin n,
    twoStateVertexDegree edges vertex * (assignment vertex).val

/-- Number of edge occurrences whose two endpoints are selected. -/
def twoStateSelectedEdges {n : ℕ}
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin 2) : ℕ :=
  (edges.map fun edge =>
    if assignment edge.1 = 1 ∧ assignment edge.2 = 1 then
      1 else 0).sum

/-- The exact assignment count at a degree/selected-edge fiber. -/
def twoStateFiberCount {n : ℕ}
    (edges : List (Fin n × Fin n)) (degree selected : ℕ) : ℕ :=
  (Finset.univ.filter fun assignment : Fin n → Fin 2 =>
    twoStateSelectedDegree edges assignment = degree ∧
      twoStateSelectedEdges edges assignment = selected).card

private theorem twoStateVertexDegree_cons {n : ℕ}
    (edge : Fin n × Fin n) (edges : List (Fin n × Fin n))
    (vertex : Fin n) :
    twoStateVertexDegree (edge :: edges) vertex =
      (if edge.1 = vertex then 1 else 0) +
        (if edge.2 = vertex then 1 else 0) +
          twoStateVertexDegree edges vertex := by
  simp [twoStateVertexDegree]

/-- The degree statistic is the sum of selected endpoint slots.
This identity counts a selected loop twice. -/
theorem twoStateSelectedDegree_eq_endpointSum {n : ℕ}
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin 2) :
    twoStateSelectedDegree edges assignment =
      (edges.map fun edge =>
        (assignment edge.1).val + (assignment edge.2).val).sum := by
  induction edges with
  | nil => simp [twoStateSelectedDegree, twoStateVertexDegree]
  | cons edge rest ih =>
      rw [twoStateSelectedDegree]
      simp only [twoStateVertexDegree_cons]
      simp only [add_mul, Finset.sum_add_distrib]
      have hfirst :
          (∑ vertex : Fin n,
            (if edge.1 = vertex then 1 else 0) *
              (assignment vertex).val) =
            (assignment edge.1).val := by
        simp
      have hsecond :
          (∑ vertex : Fin n,
            (if edge.2 = vertex then 1 else 0) *
              (assignment vertex).val) =
            (assignment edge.2).val := by
        simp
      rw [hfirst, hsecond]
      simpa [twoStateSelectedDegree] using congrArg
        (fun x : ℕ => (assignment edge.1).val +
          (assignment edge.2).val + x) ih

/-- The same endpoint statistic in the flattened source-occurrence
order used by the leaf and hub query writers. -/
theorem twoStateSelectedDegree_eq_flatEndpointSum {n : ℕ}
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin 2) :
    twoStateSelectedDegree edges assignment =
      ((edges.flatMap fun edge => [edge.1, edge.2]).map
        fun vertex => (assignment vertex).val).sum := by
  rw [twoStateSelectedDegree_eq_endpointSum]
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
      simp only [List.map_cons, List.sum_cons,
        List.flatMap_cons, List.map_append,
        List.sum_append, List.map_cons,
        List.map_nil, List.sum_nil] at *
      omega

/-- The rational single-edge weight in degree/selected-edge
coordinates. The denominator conditions use only `a,b>0`. -/
theorem positiveTwoStateMatrix_rat_factor
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (first second : Fin 2) :
    (positiveTwoStateMatrix a b c first second : ℚ) =
      (a : ℚ) * ((b : ℚ) / (a : ℚ)) ^
        (first.val + second.val) *
        (((a : ℚ) * (c : ℚ)) / ((b : ℚ) ^ 2)) ^
          (if first = 1 ∧ second = 1 then 1 else 0) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  fin_cases first <;> fin_cases second <;>
    simp only [positiveTwoStateMatrix] <;>
    norm_num <;>
    field_simp [ha0, hb0]

/-- At most two selected slots per stored edge occurrence. -/
theorem twoStateSelectedDegree_le_twice_edges {n : ℕ}
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin 2) :
    twoStateSelectedDegree edges assignment ≤
      2 * edges.length := by
  rw [twoStateSelectedDegree_eq_endpointSum]
  induction edges with
  | nil => simp
  | cons edge rest ih =>
      have hfirst := (assignment edge.1).isLt
      have hsecond := (assignment edge.2).isLt
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- At most one selected-selected mark per edge occurrence. -/
theorem twoStateSelectedEdges_le_edges {n : ℕ}
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin 2) :
    twoStateSelectedEdges edges assignment ≤ edges.length := by
  induction edges with
  | nil => simp [twoStateSelectedEdges]
  | cons edge rest ih =>
      simp only [twoStateSelectedEdges] at ih
      simp only [twoStateSelectedEdges, List.map_cons,
        List.sum_cons, List.length_cons]
      split_ifs <;> omega

/-- The fixed rational matrix value of one assignment factors through
the two statistics `D` and `H`. Repeated edges contribute separately. -/
theorem positiveTwoState_edgeWeight_factor {n : ℕ}
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin 2) :
    edgeWeight
        (fun first second =>
          (positiveTwoStateMatrix a b c first second : ℚ))
        edges assignment =
      (a : ℚ) ^ edges.length *
        ((b : ℚ) / (a : ℚ)) ^
          (twoStateSelectedDegree edges assignment) *
        (((a : ℚ) * (c : ℚ)) / ((b : ℚ) ^ 2)) ^
          (twoStateSelectedEdges edges assignment) := by
  rw [twoStateSelectedDegree_eq_endpointSum]
  induction edges with
  | nil => simp [edgeWeight, twoStateSelectedEdges]
  | cons edge rest ih =>
      have hedge := positiveTwoStateMatrix_rat_factor
        a b c ha hb (assignment edge.1) (assignment edge.2)
      simp only [edgeWeight, List.map_cons, List.prod_cons,
        List.length_cons, List.sum_cons,
        twoStateSelectedEdges] at *
      rw [hedge, ih]
      rw [pow_succ, pow_add, pow_add]
      ring

/-- No selected-selected edge occurs exactly when the selected
vertices form an independent set. -/
theorem twoStateSelectedEdges_eq_zero_iff_independent {n : ℕ}
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin 2) :
    twoStateSelectedEdges edges assignment = 0 ↔
      GraphIndependent edges (privateLeafSelected assignment) := by
  induction edges with
  | nil => simp [twoStateSelectedEdges, GraphIndependent]
  | cons edge rest ih =>
      have hcons :
          GraphIndependent (edge :: rest)
            (privateLeafSelected assignment) ↔
            ¬ (assignment edge.1 = 1 ∧ assignment edge.2 = 1) ∧
              GraphIndependent rest (privateLeafSelected assignment) := by
        simp [GraphIndependent, privateLeafSelected]
      by_cases hbad : assignment edge.1 = 1 ∧ assignment edge.2 = 1
      · simp [twoStateSelectedEdges, hbad, hcons]
      · simp only [twoStateSelectedEdges, List.map_cons,
          List.sum_cons, ite_eq_right hbad, zero_add]
        rw [hcons]
        simpa [hbad, twoStateSelectedEdges] using ih

/-- Summing the zero-selected-edge fibers over all possible degrees
recovers the exact natural independent-set count. -/
theorem twoStateFiberCount_zero_sum_eq_independentSet {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (∑ degree ∈ Finset.range (2 * edges.length + 1),
      twoStateFiberCount edges degree 0) =
      value independentSetNAND (ofEdges n edges) := by
  classical
  let selectedZero : Finset (Fin n → Fin 2) :=
    Finset.univ.filter fun assignment =>
      twoStateSelectedEdges edges assignment = 0
  let degrees := Finset.range (2 * edges.length + 1)
  let statistic : (Fin n → Fin 2) → ℕ :=
    twoStateSelectedDegree edges
  have hfibers := Finset.sum_card_fiberwise_eq_card_filter
    selectedZero degrees statistic
  have hleft :
      (∑ degree ∈ degrees,
        twoStateFiberCount edges degree 0) =
      ∑ degree ∈ degrees,
        (selectedZero.filter fun assignment =>
          statistic assignment = degree).card := by
    apply Finset.sum_congr rfl
    intro degree _
    simp [twoStateFiberCount, selectedZero, statistic,
      Finset.filter_filter, and_comm]
  have hright :
      (selectedZero.filter fun assignment =>
        statistic assignment ∈ degrees).card =
          selectedZero.card := by
    apply congrArg Finset.card
    ext assignment
    have hbound := twoStateSelectedDegree_le_twice_edges
      edges assignment
    have hmem : statistic assignment ∈ degrees := by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hbound)
    simp [hmem]
  have hselected : selectedZero.card =
      value independentSetNAND (ofEdges n edges) := by
    rw [value_ofEdges_eq_list]
    calc
      selectedZero.card =
          ∑ assignment : Fin n → Fin 2,
            if twoStateSelectedEdges edges assignment = 0 then
              1 else 0 := by
        simp [selectedZero, Finset.sum_boole]
      _ = ∑ assignment : Fin n → Fin 2,
            edgeWeight independentSetNAND edges assignment := by
        apply Finset.sum_congr rfl
        intro assignment _
        rw [independentSetNAND_edgeWeight_eq_indicator]
        simp [twoStateSelectedEdges_eq_zero_iff_independent]
  rw [show Finset.range (2 * edges.length + 1) = degrees from rfl]
  rw [hleft, hfibers, hright, hselected]

/-- Any sum depending only on the two statistics can be grouped by
their bounded degree and selected-edge fibers. This is the common
coefficient table for the leaf and hub interpolation formulas. -/
theorem twoState_sum_eq_fiber_sum {n : ℕ} {R : Type*}
    [AddCommMonoid R]
    (edges : List (Fin n × Fin n)) (f : ℕ → ℕ → R) :
    (∑ assignment : Fin n → Fin 2,
      f (twoStateSelectedDegree edges assignment)
        (twoStateSelectedEdges edges assignment)) =
    ∑ degree ∈ Finset.range (2 * edges.length + 1),
      ∑ selected ∈ Finset.range (edges.length + 1),
        (twoStateFiberCount edges degree selected) •
          f degree selected := by
  classical
  let degreeRange := Finset.range (2 * edges.length + 1)
  let selectedRange := Finset.range (edges.length + 1)
  let grid := degreeRange ×ˢ selectedRange
  let statistic : (Fin n → Fin 2) → ℕ × ℕ :=
    fun assignment =>
      (twoStateSelectedDegree edges assignment,
        twoStateSelectedEdges edges assignment)
  have hmaps : ∀ assignment ∈
      (Finset.univ : Finset (Fin n → Fin 2)),
      statistic assignment ∈ grid := by
    intro assignment _
    change (twoStateSelectedDegree edges assignment,
      twoStateSelectedEdges edges assignment) ∈
        degreeRange ×ˢ selectedRange
    rw [Finset.mem_product]
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (twoStateSelectedDegree_le_twice_edges edges assignment)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (twoStateSelectedEdges_le_edges edges assignment))⟩
  have hgroup := Finset.sum_fiberwise_of_maps_to hmaps
    (fun assignment : Fin n → Fin 2 =>
      f (twoStateSelectedDegree edges assignment)
        (twoStateSelectedEdges edges assignment))
  have hinner (degree selected : ℕ) :
      (∑ assignment ∈
          (Finset.univ : Finset (Fin n → Fin 2)) with
          statistic assignment = (degree, selected),
          f (twoStateSelectedDegree edges assignment)
            (twoStateSelectedEdges edges assignment)) =
        (twoStateFiberCount edges degree selected) •
          f degree selected := by
    have hfilter :
        (Finset.univ.filter fun assignment : Fin n → Fin 2 =>
          statistic assignment = (degree, selected)) =
        Finset.univ.filter fun assignment : Fin n → Fin 2 =>
          twoStateSelectedDegree edges assignment = degree ∧
            twoStateSelectedEdges edges assignment = selected := by
      ext assignment
      simp [statistic, Prod.mk.injEq]
    rw [hfilter]
    calc
      (∑ assignment ∈
        (Finset.univ.filter fun assignment : Fin n → Fin 2 =>
          twoStateSelectedDegree edges assignment = degree ∧
            twoStateSelectedEdges edges assignment = selected),
        f (twoStateSelectedDegree edges assignment)
          (twoStateSelectedEdges edges assignment)) =
          ∑ _assignment ∈
            (Finset.univ.filter fun assignment : Fin n → Fin 2 =>
              twoStateSelectedDegree edges assignment = degree ∧
                twoStateSelectedEdges edges assignment = selected),
            f degree selected := by
        apply Finset.sum_congr rfl
        intro assignment hmem
        have hstats := (Finset.mem_filter.mp hmem).2
        rw [hstats.1, hstats.2]
      _ = (twoStateFiberCount edges degree selected) •
            f degree selected := by
        simp [twoStateFiberCount]
  rw [← hgroup]
  change (∑ pair ∈ degreeRange ×ˢ selectedRange,
      ∑ assignment ∈
        (Finset.univ : Finset (Fin n → Fin 2)) with
        statistic assignment = pair,
        f (twoStateSelectedDegree edges assignment)
          (twoStateSelectedEdges edges assignment)) = _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro degree _
  apply Finset.sum_congr rfl
  intro selected _
  exact hinner degree selected

end SymPlGH.Problem.GraphMatrix
