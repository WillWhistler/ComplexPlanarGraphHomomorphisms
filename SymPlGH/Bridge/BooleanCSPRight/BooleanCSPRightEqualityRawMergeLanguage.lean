module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMergeValue

/-!
# Removing an adjoined right equality from a numeric CSP language

The original language may have one foreign EQ₂ label absent from the
target language. Surviving rows need only keep their ordered weights
under the target interpretation. The selected equality row is
recognized by its local truth table. Numeric variable fusion then has
the same factor-two law without requiring EQ₂ in the target language.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Problem
open scoped BigOperators

variable {K : Type} [CommSemiring K]

private def RawInstance.equalitySurvivorWeight
    (L : WeightedLanguage K 2) (code : RawInstance)
    (selected : Fin code.constraints.length)
    (assignment : Fin code.variableCount → Fin 2) : K :=
  ((code.constraints.eraseIdx selected.val).map
    (fun item => item.weightAt L code.variableCount assignment)).prod

/-- Exact native CSP value after deleting one foreign EQ₂ occurrence
and interpreting every surviving label in the smaller language. -/
theorem RawInstance.eraseEqualityKeepSlot_partitionFunction_changeLanguage
    (foreign original : WeightedLanguage K 2)
    (code : RawInstance)
    (hforeign : code.WellFormed foreign.toIndexedArityFamily)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hne : first ≠ second)
    (hsurvivor : ∀ item ∈ code.constraints.eraseIdx selected.val,
      item.WellFormed original.toIndexedArityFamily code.variableCount)
    (hsame : ∀ item ∈ code.constraints.eraseIdx selected.val,
      ∀ assignment : Fin code.variableCount → Fin 2,
        item.weightAt original code.variableCount assignment =
          item.weightAt foreign code.variableCount assignment)
    (hselected : ∀ assignment : Fin code.variableCount → Fin 2,
      (code.constraints.get selected).weightAt foreign
          code.variableCount assignment =
        (if assignment first = assignment second then 1 else 0 : K)) :
    ((code.eraseEqualityKeepSlot selected first second).denoteWeighted original
      (code.eraseEqualityKeepSlot_wellFormed
        original.toIndexedArityFamily selected first second hsurvivor)).partitionFunction =
      (2 : K) * (code.denoteWeighted foreign hforeign).partitionFunction := by
  classical
  have hweight (assignment : Fin code.variableCount → Fin 2) :
      code.equalitySurvivorWeight original selected assignment =
        code.equalitySurvivorWeight foreign selected assignment := by
    unfold RawInstance.equalitySurvivorWeight
    apply congrArg List.prod
    apply List.map_congr_left
    intro item hmem
    exact hsame item hmem assignment
  have hnew (assignment : Fin code.variableCount → Fin 2) :
      ((code.eraseEqualityKeepSlot selected first second).denoteWeighted original
        (code.eraseEqualityKeepSlot_wellFormed
          original.toIndexedArityFamily selected first second hsurvivor)).assignmentWeight
            assignment =
        code.equalitySurvivorWeight original selected
          (SymPlGH.Bridge.mergeAssignmentKeepSlot
            first second assignment) := by
    rw [RawInstance.assignmentWeight_eq_rawProduct original
      (code.eraseEqualityKeepSlot selected first second)
      (code.eraseEqualityKeepSlot_wellFormed
        original.toIndexedArityFamily selected first second hsurvivor) assignment]
    simp only [RawInstance.eraseEqualityKeepSlot,
      List.map_map, RawInstance.equalitySurvivorWeight]
    apply congrArg List.prod
    apply List.map_congr_left
    intro item hmem
    exact item.redirectVariable_weightAt original
      code.variableCount first second (hsurvivor item hmem) assignment
  change (∑ assignment : Fin code.variableCount → Fin 2,
      ((code.eraseEqualityKeepSlot selected first second).denoteWeighted original
        (code.eraseEqualityKeepSlot_wellFormed
          original.toIndexedArityFamily selected first second hsurvivor)).assignmentWeight assignment) =
    (2 : K) * (∑ assignment : Fin code.variableCount → Fin 2,
      (code.denoteWeighted foreign hforeign).assignmentWeight assignment)
  calc
    _ = ∑ assignment : Fin code.variableCount → Fin 2,
        code.equalitySurvivorWeight foreign selected
          (SymPlGH.Bridge.mergeAssignmentKeepSlot
            first second assignment) := by
          apply Finset.sum_congr rfl
          intro assignment _
          rw [hnew, hweight]
    _ = (2 : K) *
        (∑ assignment : Fin code.variableCount → Fin 2,
          (if assignment first = assignment second then 1 else 0 : K) *
            code.equalitySurvivorWeight foreign selected assignment) := by
          simpa only [Fintype.card_fin, Nat.cast_ofNat] using
            SymPlGH.Bridge.sum_binaryEquality_merge_keepSlot
              first second hne (code.equalitySurvivorWeight foreign selected)
    _ = _ := by
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          apply Finset.sum_congr rfl
          intro assignment _
          exact (code.assignmentWeight_eq_equality_mul_survivor
            foreign hforeign selected first second hselected assignment).symm

end SymPlGH.Problem.CSP
