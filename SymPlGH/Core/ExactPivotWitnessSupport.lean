module

public import SymPlGH.Core.ExactPivotWitnessInsert

/-!
# Provenance of computed sample-coordinate lists

Every coefficient produced by witnessed reduction comes from the
input pivot rows. Starting from the empty basis, inserting a genuine
sample therefore ensures that all later coordinate output labels are
among the retained samples. This identifies the oracle queries needed
to use a computed weighted-list equation.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F]

/-- Every output coefficient label comes from a witness in an input
pivot row. -/
theorem witnessedPivotReduce_coefficients_supported
    (feature : A → I → F)
    (rows : List (WitnessedPivotRow feature))
    (samples : List A)
    (hsupport : ∀ row ∈ rows,
      ∀ pair ∈ row.coefficients, pair.1 ∈ samples)
    (vector : I → F) :
    ∀ pair ∈ (witnessedPivotReduce rows vector).2,
      pair.1 ∈ samples := by
  induction rows generalizing vector with
  | nil => simp [witnessedPivotReduce]
  | cons row rows ih =>
      intro pair hpair
      have hhead : ∀ old ∈ row.coefficients,
          old.1 ∈ samples :=
        hsupport row (List.mem_cons_self)
      have htail : ∀ oldRow ∈ rows,
          ∀ old ∈ oldRow.coefficients,
            old.1 ∈ samples := by
        intro oldRow hold
        exact hsupport oldRow (List.mem_cons_of_mem _ hold)
      change pair ∈
        (row.coefficients.map fun old =>
          (old.1,
            (vector row.pivot / row.vector row.pivot) * old.2)) ++
          (witnessedPivotReduce rows
            (vector -
              (vector row.pivot / row.vector row.pivot) •
                row.vector)).2 at hpair
      rcases List.mem_append.mp hpair with hleft | hright
      · obtain ⟨old, hold, hpair⟩ := List.mem_map.mp hleft
        subst pair
        exact hhead old hold
      · exact ih htail _ pair hright

/-- The labels in every row witness of a basis occur in its genuine
sample list. -/
def WitnessedPivotSampleBasis.Supported
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature) : Prop :=
  ∀ row ∈ basis.rows,
    ∀ pair ∈ row.coefficients, pair.1 ∈ basis.samples

/-- The empty basis is supported. -/
theorem WitnessedPivotSampleBasis.empty_supported
    (feature : A → I → F) :
    (WitnessedPivotSampleBasis.empty feature).Supported
      feature := by
  intro row hrow
  simp [WitnessedPivotSampleBasis.empty] at hrow

/-- Extending a basis keeps it supported. -/
theorem WitnessedPivotSampleBasis.extendAt_supported
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature)
    (hsupport : basis.Supported feature)
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    (basis.extendAt feature sample pivot hpivot).Supported
      feature := by
  intro row hrow pair hpair
  change row ∈
    basis.rows ++ [witnessedRemainderRow feature basis.rows
      sample pivot] at hrow
  rcases List.mem_append.mp hrow with hold | hnew
  · have hs := hsupport row hold pair hpair
    exact List.mem_append_left _ hs
  · have hroweq : row =
        witnessedRemainderRow feature basis.rows sample pivot := by
      simpa using hnew
    subst row
    change pair ∈
      witnessedRemainderCoefficients feature basis.rows sample at hpair
    unfold witnessedRemainderCoefficients at hpair
    rcases List.mem_cons.mp hpair with hhead | htail
    · subst pair
      exact List.mem_append_right _ (by simp)
    · obtain ⟨old, hold, hpair⟩ := List.mem_map.mp htail
      subst pair
      have hs := witnessedPivotReduce_coefficients_supported
        feature basis.rows basis.samples hsupport
          (feature sample) old hold
      exact List.mem_append_left _ hs

section ComputableInsert

variable [DecidableEq F]

end ComputableInsert

end SymPlGH
