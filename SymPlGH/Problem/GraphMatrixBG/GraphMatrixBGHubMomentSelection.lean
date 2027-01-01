module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubCoefficientIdentity
public import Mathlib.Tactic

/-!
# Exact selection by the three physical hub moments

The h-, t-, and u-copy blocks in the graph printer expose,
respectively, the ordered hub entry, the product of paired spokes,
and the product of first-hub spokes. At the nodes (s,s^n,s^k), those
three tests are exactly the class and count predicates used by the
two-spin coefficient identity.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The first hub moment of a configuration. -/
def BGHubClassChart.hubMomentFirst {d n : ℕ}
    (chart : BGHubClassChart d)
    (config : (Fin n → Fin d) × (Fin d × Fin d)) : ℚ :=
  chart.B config.2.1 config.2.2

/-- The second hub moment of a configuration. -/
def BGHubClassChart.hubMomentSecond {d n : ℕ}
    (chart : BGHubClassChart d)
    (config : (Fin n → Fin d) × (Fin d × Fin d)) : ℚ :=
  ∏ v : Fin n,
    chart.B (config.1 v) config.2.1 *
      chart.B (config.1 v) config.2.2

/-- The third hub moment of a configuration. -/
def BGHubClassChart.hubMomentThird {d n : ℕ}
    (chart : BGHubClassChart d)
    (config : (Fin n → Fin d) × (Fin d × Fin d)) : ℚ :=
  ∏ v : Fin n, chart.B (config.1 v) config.2.1

/-- The three exact moment bases select the correct physical class
configuration, including n=0 and k=0. -/
theorem BGHubClassChart.momentNodes_selected_iff
    {d n : ℕ} (chart : BGHubClassChart d)
    (assignment : Fin n → Fin d)
    (p q : Fin d) (k : ℕ) :
    chart.hubMomentFirst (assignment, (p, q)) = chart.s ∧
      chart.hubMomentSecond (assignment, (p, q)) = chart.s ^ n ∧
      chart.hubMomentThird (assignment, (p, q)) = chart.s ^ k ↔
    chart.B p q = chart.s ∧
      (∀ v, chart.B (assignment v) p = 1 ∨
        chart.B (assignment v) q = 1) ∧
      chart.secondClassCount p assignment = k := by
  constructor
  · rintro ⟨hpq, hsecond, hthird⟩
    have hall := (chart.allSpokeProducts_eq_pow_iff
      p q hpq assignment).mp hsecond
    have hthirdValue :=
      chart.firstSpokeProduct_eq_pow p q hpq assignment hall
    change (∏ v : Fin n,
      chart.B (assignment v) p) = chart.s ^ k at hthird
    rw [hthirdValue] at hthird
    exact ⟨hpq, hall,
      (pow_right_injective₀ chart.sPositive
        (ne_of_lt chart.sStrict)) hthird⟩
  · rintro ⟨hpq, hall, hcount⟩
    refine ⟨hpq, ?_, ?_⟩
    · exact (chart.allSpokeProducts_eq_pow_iff
        p q hpq assignment).mpr hall
    · change (∏ v : Fin n,
        chart.B (assignment v) p) = chart.s ^ k
      rw [chart.firstSpokeProduct_eq_pow
        p q hpq assignment hall, hcount]

/-- The third moment's exponent is the number of ones in the exact
spin word extracted from the selected first-hub class. -/
theorem BGHubClassChart.spinOneCount_eq_secondClassCount
    {d n : ℕ} (chart : BGHubClassChart d)
    (p : Fin d) (assignment : Fin n → Fin d) :
    chart.spinOneCount
      (fun v => chart.spin p (assignment v)) =
      chart.secondClassCount p assignment := by
  unfold BGHubClassChart.spinOneCount
    BGHubClassChart.secondClassCount
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (chart.spin_eq_zero_iff p (assignment v))

end SymPlGH.Problem.GraphMatrix
