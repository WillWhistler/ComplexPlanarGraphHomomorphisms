module

public import SymPlGH.Hardness.Ordinary.Chart.ChartNested

/-!
# The inputs of the chart

Section 34: the lattice widths
(`chart_lattice_widths`) and the nested projection (`chart_nested`, from the
crossed tests) discharge all of `ChartInputs` but the Kronecker form of Lemma 35.4
on the support components (`KroneckerInputs`). With the planar nonnegative
theorem this gives `FactorFormTheorem` (`factorFormTheorem_of_tests`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Core SymPlGH.TwoSorted

/-- **The Kronecker form of Lemma 35.4** at every saturation datum of an extremal pump
of a nonhard lift with normalized diagonal: on an infinite set of `z ∈ (0, 1)`, the
diamond of the isotropic family on the support components is an Ising kernel
read through the cube labels. -/
def KroneckerInputs : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → ¬ IsTuringHard P →
    ∀ X, IsExtremalPump P L X → ∀ S : SelectedSaturation L.core core_isHadamard X,
      ∃ Sz : Set ℝ, Sz.Infinite ∧ (∀ z ∈ Sz, 0 < z ∧ z < 1) ∧ EndpointKronecker L.core S.endN Sz

/-- **The inputs of the chart** from the crossed tests at the ordinary lifts and the
Kronecker form. -/
theorem chartInputs_of_exact (crossed : CrossedTestsExact) (kron : KroneckerInputs) :
    ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) →
      ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ChartInputs P L X := by
  intro q P L hdiag nh X hX S
  obtain ⟨l1, l2, l3, l4⟩ := chart_lattice_widths nh hX S
  exact ⟨l1, l2, l3, l4, chart_nested (crossed P nh L) nh hX S l3 l4, kron P L hdiag nh X hX S⟩

/-- **The inputs of the chart** from the crossed tests and the Kronecker form. -/
theorem chartInputs_of (crossed : CrossedTestsStatement) (kron : KroneckerInputs) :
    ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) →
      ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ChartInputs P L X :=
  chartInputs_of_exact crossed.exact kron

/-- **(for Theorem 35.1)** from the planar nonnegative theorem, the crossed tests at the
ordinary lifts and the Kronecker form. -/
theorem factorFormTheorem_of_tests_exact (I1 : ActualNonnegativeClassTheorem)
    (crossed : CrossedTestsExact) (kron : KroneckerInputs) : FactorFormTheorem :=
  factorFormTheorem_of I1 (chartInputs_of_exact crossed kron)

/-- **(for Theorem 35.1)** from the planar nonnegative theorem, the crossed tests and
the Kronecker form. -/
theorem factorFormTheorem_of_tests (I1 : ActualNonnegativeClassTheorem)
    (crossed : CrossedTestsStatement) (kron : KroneckerInputs) : FactorFormTheorem :=
  factorFormTheorem_of_tests_exact I1 crossed.exact kron

end SymPlGH.Hardness.Ordinary.Chart
