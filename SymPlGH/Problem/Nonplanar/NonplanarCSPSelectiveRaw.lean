module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectivePower
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Checked raw CSP codes for selective power queries

The code appends `k` further copies of just the constraint records
with one chosen language label. All copies retain the source variable
count and exact scopes. At each assignment, the query weight is the
unchanged product times the `(k+1)`-st power of the selected product.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical BigOperators

variable {K : Type*} [Field K] {d : ℕ}

/-- Filtering a list before taking a mapped product is the same as
replacing excluded factors by one. -/
theorem list_prod_filter_map_eq_prod_ite
    {A M : Type*} [CommMonoid M]
    (values : List A) (p : A → Prop) [DecidablePred p]
    (f : A → M) :
    ((values.filter p).map f).prod =
      (values.map fun item => if p item then f item else 1).prod := by
  induction values with
  | nil => simp
  | cons head tail ih =>
      by_cases hp : p head
      · simp [hp, ih]
      · simp [hp, ih]

/-- Append `k` copies of the records bearing the chosen label. -/
def RawInstance.repeatSelectedConstraints
    (code : RawInstance) (chosen k : ℕ) : RawInstance where
  variableCount := code.variableCount
  constraints := code.constraints ++
    (List.replicate k
      (code.constraints.filter (fun item => item.label = chosen))).flatten

/-- Repeating the selected constraints does not change the variable count. -/
@[simp] theorem RawInstance.repeatSelectedConstraints_variableCount
    (code : RawInstance) (chosen k : ℕ) :
    (code.repeatSelectedConstraints chosen k).variableCount =
      code.variableCount := rfl

/-- Record validation is preserved by selective copying. -/
theorem RawInstance.repeatSelectedConstraints_wellFormed
    (code : RawInstance)
    (family : IndexedArityFamily)
    (hwell : code.WellFormed family)
    (chosen k : ℕ) :
    (code.repeatSelectedConstraints chosen k).WellFormed family := by
  constructor
  intro item hmem
  simp only [RawInstance.repeatSelectedConstraints,
    List.mem_append] at hmem
  rcases hmem with hsource | hcopies
  · exact hwell.constraintWellFormed item hsource
  · obtain ⟨values, hvalues, hitem⟩ :=
      List.mem_flatten.mp hcopies
    have hsame : values = code.constraints.filter
        (fun item => item.label = chosen) :=
      (List.mem_replicate.mp hvalues).2
    subst values
    exact hwell.constraintWellFormed item
      (List.mem_of_mem_filter hitem)

/-- Product of selected record values under one assignment. -/
def RawInstance.selectedRawWeight
    (L : WeightedLanguage K d)
    (code : RawInstance)
    (chosen : ℕ)
    (assignment : Fin code.variableCount → Fin d) : K :=
  ((code.constraints.filter (fun item => item.label = chosen)).map
    (fun item => item.weightAt L code.variableCount assignment)).prod

/-- Product of all unchanged record values. -/
def RawInstance.otherRawWeight
    (L : WeightedLanguage K d)
    (code : RawInstance)
    (chosen : ℕ)
    (assignment : Fin code.variableCount → Fin d) : K :=
  ((code.constraints.filter (fun item => item.label ≠ chosen)).map
    (fun item => item.weightAt L code.variableCount assignment)).prod

/-- The source assignment weight splits into selected and unchanged
raw record products. -/
theorem RawInstance.assignmentWeight_eq_selectedRaw_other
    (L : WeightedLanguage K d)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (chosen : ℕ)
    (assignment : Fin code.variableCount → Fin d) :
    (code.denoteWeighted L hwell).assignmentWeight assignment =
      code.selectedRawWeight L chosen assignment *
        code.otherRawWeight L chosen assignment := by
  rw [code.assignmentWeight_eq_rawProduct L hwell assignment]
  exact (List.prod_map_filter_mul_prod_map_filter_not
    (fun item : RawConstraint => item.label = chosen)
    (fun item => item.weightAt L code.variableCount assignment)
    code.constraints).symm

end SymPlGH.Problem.CSP
