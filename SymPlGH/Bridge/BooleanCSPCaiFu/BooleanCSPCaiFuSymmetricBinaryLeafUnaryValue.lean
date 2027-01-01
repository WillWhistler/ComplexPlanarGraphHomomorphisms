module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafPowerValue

/-! # The second pass splits the virtual powered unary into two original leaves -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- Equal raw instances have equal partition functions, whatever the well-formedness proofs. -/
theorem caiFuBinaryRawPartition_congr
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (first second : RawInstance)
    (hfirst : first.WellFormed language.toIndexedArityFamily)
    (hsecond : second.WellFormed language.toIndexedArityFamily)
    (heq : first = second) :
    (first.denoteWeighted language hfirst).partitionFunction =
      (second.denoteWeighted language hsecond).partitionFunction := by
  cases heq
  rfl

/-- Each old binary row is unchanged, while each virtual unary
`s²[1,b²]` becomes two literal copies of the original `s[1,b]`. -/
theorem caiFuBinaryNamedUnary_unaryPass_row_weight
    (P : Presentation 2) (x y z scalar b : P.K)
    (variableCount : ℕ) (item : RawConstraint)
    (hsource : item.WellFormed
      (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2)).toIndexedArityFamily
      variableCount)
    (htarget : item.WellFormed
      (caiFuBinaryNamedUnaryLanguage x y z scalar b).toIndexedArityFamily
      variableCount)
    (assignment : Fin variableCount → Fin 2) :
    item.weightAt (caiFuBinaryNamedUnaryLanguage x y z scalar b)
      variableCount assignment *
      (if item.label = 1 then
        ((caiFuBinarySelectedUnaryRows 1 item).map fun row =>
          row.weightAt (caiFuBinaryNamedUnaryLanguage x y z scalar b)
            variableCount assignment).prod
       else 1) =
    item.weightAt
      (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
      variableCount assignment := by
  have hlt : item.label < 2 := by
    simpa [caiFuBinaryNamedUnaryLanguage] using hsource.label_lt
  have hcases : item.label = 0 ∨ item.label = 1 := by omega
  rcases hcases with hzero | hone
  · simp only [hzero, zero_ne_one, ite_false, mul_one]
    rw [RawConstraint.weightAt_checked _ _ item htarget assignment,
      RawConstraint.weightAt_checked _ _ item hsource assignment]
    cases item with
    | mk label scope =>
      dsimp at hzero
      subst label
      rfl
  · have hlength : item.scope.length = 1 := by
      simpa [caiFuBinaryNamedUnaryLanguage, hone] using hsource.scopeLength
    obtain ⟨site, hscope⟩ := List.length_eq_one_iff.mp hlength
    cases item with
    | mk label scope =>
      dsimp at hone hscope
      subst label
      subst scope
      have hsite : site < variableCount :=
        hsource.variables_lt site (by simp)
      simp only [caiFuBinarySelectedUnaryRows,
        List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one,
        ite_true]
      rw [caiFuBinaryNamedUnaryRow_weightAt P x y z scalar b
          variableCount site hsite assignment,
        caiFuBinaryNamedUnaryRow_weightAt P x y z (scalar ^ 2) (b ^ 2)
          variableCount site hsite assignment]
      let state := assignment ⟨site, hsite⟩
      change (scalar * (if state = 0 then 1 else b)) *
          (scalar * (if state = 0 then 1 else b)) =
        scalar ^ 2 * (if state = 0 then 1 else b ^ 2)
      by_cases hzero : state = 0
      · simp [hzero, pow_two]
      · simp only [hzero, ite_false, pow_two]
        ring

/-- The second selected pass preserves the virtual intermediate
partition value exactly, including binary rows and empty instances. -/
theorem caiFuBinaryNamedUnary_unaryPass_value
    (P : Presentation 2) (x y z scalar b : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))) :
    let target := caiFuBinarySelectedUnaryRawStep 1 1 input.val.1
    (target.denoteWeighted
      (caiFuBinaryNamedUnaryLanguage x y z scalar b)
      (caiFuBinaryNamedUnary_step_wellFormed
        P x y z (scalar ^ 2) (b ^ 2) scalar b 1 input)).partitionFunction =
    (input.val.1.denoteWeighted
      (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
      input.property.wellFormed).partitionFunction := by
  dsimp only
  have hwell := caiFuBinaryNamedUnary_step_wellFormed
    P x y z (scalar ^ 2) (b ^ 2) scalar b 1 input
  have hvalue := caiFuBinarySelectedUnaryRawStep_partitionFunction_of_local
    P (caiFuBinaryNamedUnaryLanguage x y z (scalar ^ 2) (b ^ 2))
      (caiFuBinaryNamedUnaryLanguage x y z scalar b) input
      1 1 hwell 1 (by
        intro assignment item hitem
        have hsource := input.property.wellFormed.constraintWellFormed item hitem
        have htarget : item.WellFormed
            (caiFuBinaryNamedUnaryLanguage x y z scalar b).toIndexedArityFamily
            input.val.1.variableCount :=
          hwell.constraintWellFormed item (by
            simp [caiFuBinarySelectedUnaryRawStep, hitem])
        simpa using caiFuBinaryNamedUnary_unaryPass_row_weight
          P x y z scalar b input.val.1.variableCount item
          hsource htarget assignment)
  simpa using hvalue

/-- Both physical selected-leaf passes realize the double power:
the intermediate virtual unary is split into two actual named leaves. -/
theorem caiFuBinaryNamedPower_two_value
    (P : Presentation 2) (x y z scalar b : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (SymPlGH.Problem.GraphMatrix.matrixLanguage
        (caiFuBinaryDressedMatrix x y z b 2))) :
    let virtual := caiFuBinaryNamedUnaryLanguage
      x y z (scalar ^ 2) (b ^ 2)
    let first :=
      (caiFuBinarySelectedLeafPlanarSourceProgram P
        (SymPlGH.Problem.GraphMatrix.matrixLanguage
          (caiFuBinaryDressedMatrix x y z b 2)) virtual
        0 1 (fun source =>
          caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
            (caiFuBinaryDressedMatrix x y z b 2)
            x y z (scalar ^ 2) (b ^ 2)
            source.val.1 0 source.property.wellFormed)).run input
    let second := caiFuBinarySelectedUnaryRawStep 1 1 first.val.1
    (second.denoteWeighted
      (caiFuBinaryNamedUnaryLanguage x y z scalar b)
      (caiFuBinaryNamedUnary_step_wellFormed
        P x y z (scalar ^ 2) (b ^ 2) scalar b 1 first)).partitionFunction =
    scalar ^ (4 * input.val.1.constraints.length) *
      (input.val.1.denoteWeighted
        (SymPlGH.Problem.GraphMatrix.matrixLanguage
          (caiFuBinaryDressedMatrix x y z b 2))
        input.property.wellFormed).partitionFunction := by
  dsimp only
  let virtual := caiFuBinaryNamedUnaryLanguage
    x y z (scalar ^ 2) (b ^ 2)
  let first :=
    (caiFuBinarySelectedLeafPlanarSourceProgram P
      (SymPlGH.Problem.GraphMatrix.matrixLanguage
        (caiFuBinaryDressedMatrix x y z b 2)) virtual
      0 1 (fun source =>
        caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
          (caiFuBinaryDressedMatrix x y z b 2)
          x y z (scalar ^ 2) (b ^ 2)
          source.val.1 0 source.property.wellFormed)).run input
  calc
    _ = (first.val.1.denoteWeighted virtual
          first.property.wellFormed).partitionFunction := by
        exact caiFuBinaryNamedUnary_unaryPass_value
          P x y z scalar b first
    _ = _ := by
      have hrun := caiFuBinarySelectedLeafPlanarSourceProgram_run_val
        P (SymPlGH.Problem.GraphMatrix.matrixLanguage
          (caiFuBinaryDressedMatrix x y z b 2)) virtual
          0 1 (fun source =>
            caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
              (caiFuBinaryDressedMatrix x y z b 2)
              x y z (scalar ^ 2) (b ^ 2)
              source.val.1 0 source.property.wellFormed) input
      change first.val = _ at hrun
      have hcode : first.val.1 =
          caiFuBinarySelectedUnaryRawStep 0 1 input.val.1 :=
        congrArg Prod.fst hrun
      exact (caiFuBinaryRawPartition_congr P virtual
        first.val.1 (caiFuBinarySelectedUnaryRawStep 0 1 input.val.1)
        first.property.wellFormed
        (caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
          (caiFuBinaryDressedMatrix x y z b 2)
          x y z (scalar ^ 2) (b ^ 2)
          input.val.1 0 input.property.wellFormed)
        hcode).trans (caiFuBinaryNamedPower_two_first_value
          P x y z scalar b input)

end SymPlGH.Bridge
