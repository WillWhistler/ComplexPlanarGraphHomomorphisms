module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafBinaryValue

/-! # Exact value of the selected binary leaf powers -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open scoped Classical BigOperators

private theorem binarySourceLabels_zero
    (P : Presentation 2) (M : Fin 2 → Fin 2 → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P (matrixLanguage M))
    (item : RawConstraint) (hitem : item ∈ input.val.1.constraints) :
    item.label = 0 := by
  have hlt := (input.property.wellFormed.constraintWellFormed item hitem).label_lt
  simp [matrixLanguage] at hlt
  omega

private theorem binarySourceFilter_all
    (P : Presentation 2) (M : Fin 2 → Fin 2 → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P (matrixLanguage M)) :
    (input.val.1.constraints.filter fun item => item.label = 0) =
      input.val.1.constraints := by
  exact List.filter_eq_self.mpr (by
    intro item hitem
    simpa using binarySourceLabels_zero P M input item hitem)

private theorem binarySourceFilter_none
    (P : Presentation 2) (M : Fin 2 → Fin 2 → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P (matrixLanguage M)) :
    (input.val.1.constraints.filter fun item => item.label = 1) = [] := by
  exact List.filter_eq_nil_iff.mpr (by
    intro item hitem
    simp [binarySourceLabels_zero P M input item hitem])

private theorem binaryNamed_oldRow_weight
    (P : Presentation 2) (x y z scalar b : P.K)
    (variableCount : ℕ) (item : RawConstraint)
    (hitem : item.WellFormed
      (matrixLanguage (caiFuSymmetricBinaryMatrix x y z)).toIndexedArityFamily
      variableCount)
    (assignment : Fin variableCount → Fin 2) :
    item.weightAt (caiFuBinaryNamedUnaryLanguage x y z scalar b)
      variableCount assignment =
    item.weightAt (matrixLanguage (caiFuSymmetricBinaryMatrix x y z))
      variableCount assignment := by
  have hlabel : item.label = 0 := by
    have hlt := hitem.label_lt
    simp [matrixLanguage] at hlt
    omega
  have htarget : item.WellFormed
      (caiFuBinaryNamedUnaryLanguage x y z scalar b).toIndexedArityFamily
      variableCount := by
    refine ⟨?_, ?_, hitem.variables_lt⟩
    · simp [caiFuBinaryNamedUnaryLanguage, hlabel]
    · simpa [caiFuBinaryNamedUnaryLanguage, matrixLanguage, hlabel]
        using hitem.scopeLength
  rw [RawConstraint.weightAt_checked _ _ item htarget assignment,
      RawConstraint.weightAt_checked _ _ item hitem assignment]
  cases item with
  | mk label scope =>
    dsimp at hlabel
    subst label
    rfl

/-- The zero-power branch prints no leaves and has exactly the same
partition value in the two-symbol target language. -/
theorem caiFuBinaryNamedPower_zero_value
    (P : Presentation 2) (x y z scalar b : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b 0))) :
    let target := caiFuBinarySelectedUnaryRawStep 1 1 input.val.1
    (target.denoteWeighted
      (caiFuBinaryNamedUnaryLanguage x y z scalar b)
      (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 0)
        x y z scalar b input.val.1 1 input.property.wellFormed)).partitionFunction =
    (input.val.1.denoteWeighted
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b 0))
      input.property.wellFormed).partitionFunction := by
  dsimp only
  have hnone := binarySourceFilter_none P
    (caiFuBinaryDressedMatrix x y z b 0) input
  have hvalue := caiFuBinarySelectedUnaryRawStep_partitionFunction_of_local
    P (matrixLanguage (caiFuBinaryDressedMatrix x y z b 0))
      (caiFuBinaryNamedUnaryLanguage x y z scalar b) input
      1 1
      (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 0)
        x y z scalar b input.val.1 1 input.property.wellFormed)
      1 (by
        intro assignment item hitem
        have hlabel := binarySourceLabels_zero P
          (caiFuBinaryDressedMatrix x y z b 0) input item hitem
        have hne : item.label ≠ 1 := by omega
        simp only [hne, ite_false, mul_one, one_mul]
        simpa [caiFuBinaryDressedMatrix] using
          binaryNamed_oldRow_weight P x y z scalar b
            input.val.1.variableCount item
            (by simpa [caiFuBinaryDressedMatrix] using
              input.property.wellFormed.constraintWellFormed item hitem)
            assignment)
  simpa [hnone] using hvalue

/-- One named unary at each binary port costs exactly `scalar²`
for every original ordered binary row. -/
theorem caiFuBinaryNamedPower_one_value
    (P : Presentation 2) (x y z scalar b : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b 1))) :
    let target := caiFuBinarySelectedUnaryRawStep 0 1 input.val.1
    (target.denoteWeighted
      (caiFuBinaryNamedUnaryLanguage x y z scalar b)
      (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 1)
        x y z scalar b input.val.1 0 input.property.wellFormed)).partitionFunction =
    scalar ^ (2 * input.val.1.constraints.length) *
    (input.val.1.denoteWeighted
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b 1))
      input.property.wellFormed).partitionFunction := by
  dsimp only
  have hall := binarySourceFilter_all P
    (caiFuBinaryDressedMatrix x y z b 1) input
  have hvalue := caiFuBinarySelectedUnaryRawStep_partitionFunction_of_local
    P (matrixLanguage (caiFuBinaryDressedMatrix x y z b 1))
      (caiFuBinaryNamedUnaryLanguage x y z scalar b) input
      0 1
      (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 1)
        x y z scalar b input.val.1 0 input.property.wellFormed)
      (scalar ^ 2) (by
        intro assignment item hitem
        have hlabel := binarySourceLabels_zero P
          (caiFuBinaryDressedMatrix x y z b 1) input item hitem
        simp only [hlabel, ite_true]
        apply caiFuBinaryNamedUnary_binaryRow_weight P
          (caiFuBinaryDressedMatrix x y z b 1)
          x y z scalar b (scalar ^ 2)
        · intro first second
          simpa [caiFuBinaryDressedMatrix] using
            caiFuSymmetricBinary_scaledDressed_entry
              x y z scalar b first second
        · exact input.property.wellFormed.constraintWellFormed item hitem)
  rw [hall] at hvalue
  simpa only [← pow_mul] using hvalue

/-- The first pass of the double-leaf branch prints one virtual
`s²[1,b²]` unary at each binary port. The second pass later splits it
into two original named unaries. -/
theorem caiFuBinaryNamedPower_two_first_value
    (P : Presentation 2) (x y z scalar b : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b 2))) :
    let target := caiFuBinarySelectedUnaryRawStep 0 1 input.val.1
    (target.denoteWeighted
      (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
      (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 2)
        x y z (scalar ^ 2) (b ^ 2)
        input.val.1 0 input.property.wellFormed)).partitionFunction =
    scalar ^ (4 * input.val.1.constraints.length) *
    (input.val.1.denoteWeighted
      (matrixLanguage (caiFuBinaryDressedMatrix x y z b 2))
      input.property.wellFormed).partitionFunction := by
  dsimp only
  have hall := binarySourceFilter_all P
    (caiFuBinaryDressedMatrix x y z b 2) input
  have hvalue := caiFuBinarySelectedUnaryRawStep_partitionFunction_of_local
    P (matrixLanguage (caiFuBinaryDressedMatrix x y z b 2))
      (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2)) input
      0 1
      (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
        (caiFuBinaryDressedMatrix x y z b 2)
        x y z (scalar ^ 2) (b ^ 2)
        input.val.1 0 input.property.wellFormed)
      (scalar ^ 4) (by
        intro assignment item hitem
        have hlabel := binarySourceLabels_zero P
          (caiFuBinaryDressedMatrix x y z b 2) input item hitem
        simp only [hlabel, ite_true]
        apply caiFuBinaryNamedUnary_binaryRow_weight P
          (caiFuBinaryDressedMatrix x y z b 2)
          x y z (scalar ^ 2) (b ^ 2) (scalar ^ 4)
        · intro first second
          have hh := caiFuSymmetricBinary_scaledDressed_entry
            x y z (scalar ^ 2) (b ^ 2) first second
          simpa only [caiFuBinaryDressedMatrix,
            show (2 : Fin 3).val = 2 by decide,
            show 2 * (2 : ℕ) = 4 by decide,
            show (scalar ^ 2) ^ 2 = scalar ^ 4 by ring,
            show (b ^ 2) ^ 2 = b ^ 4 by ring] using hh
        · exact input.property.wellFormed.constraintWellFormed item hitem)
  rw [hall] at hvalue
  simpa only [← pow_mul] using hvalue

end SymPlGH.Bridge
