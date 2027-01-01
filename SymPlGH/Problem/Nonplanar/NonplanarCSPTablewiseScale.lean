module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPTableScale

/-!
# Per-label scaling of a finite CSP language

Each fixed language label may carry its own scalar. Every occurrence
contributes that label's scalar, so the entire partition value is
multiplied by a factor determined by the public constraint list.
-/

@[expose] public section

namespace SymPlGH.Problem
open scoped Classical BigOperators
variable {d : ℕ}

/-- Scale each local table by a fixed scalar attached to its language
label. -/
def WeightedLanguage.scaleByLabel
    {F : Type*} [CommSemiring F]
    (L : WeightedLanguage F d)
    (scale : Fin L.signatureCount → F) :
    WeightedLanguage F d where
  signatureCount := L.signatureCount
  arity := L.arity
  signature label assignment := scale label * L.signature label assignment

/-- The assignment-weight correction is the product of the scalars
of the stored constraint occurrences. -/
theorem CSP.RawInstance.assignmentWeight_scaleByLabel
    {F : Type*} [CommSemiring F]
    (L : WeightedLanguage F d)
    (scale : Fin L.signatureCount → F)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin d) :
    (code.denoteWeighted (L.scaleByLabel scale) hwell).assignmentWeight
        assignment =
      (∏ constraint : Fin code.constraints.length,
        scale (code.labelAt hwell constraint)) *
        (code.denoteWeighted L hwell).assignmentWeight assignment := by
  change
    (∏ constraint : Fin code.constraints.length,
      scale (code.labelAt hwell constraint) *
        L.signature (code.labelAt hwell constraint)
          (fun port => assignment
            (code.variableAt hwell constraint port))) =
      (∏ constraint : Fin code.constraints.length,
        scale (code.labelAt hwell constraint)) *
        (∏ constraint : Fin code.constraints.length,
          L.signature (code.labelAt hwell constraint)
            (fun port => assignment
              (code.variableAt hwell constraint port)))
  simp [Finset.prod_mul_distrib]

/-- The same source-paid correction multiplies the partition value,
independently of the assignment. -/
theorem CSP.RawInstance.partitionFunction_scaleByLabel
    {F : Type*} [CommSemiring F]
    (L : WeightedLanguage F d)
    (scale : Fin L.signatureCount → F)
    (code : CSP.RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily) :
    (code.denoteWeighted (L.scaleByLabel scale) hwell).partitionFunction =
      (∏ constraint : Fin code.constraints.length,
        scale (code.labelAt hwell constraint)) *
        (code.denoteWeighted L hwell).partitionFunction := by
  unfold CSP.WeightedInstance.partitionFunction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  exact CSP.RawInstance.assignmentWeight_scaleByLabel
    L scale code hwell assignment

end SymPlGH.Problem
