module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawRowCertificate

/-!
# Self-equality row erasure

If both ordered EQ₂ ports name the same numeric variable, its local
factor is identically one. Deleting the row therefore preserves the
partition value, including arbitrary other loops and isolated slots.
The distinct-endpoint theorem carries the factor two.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped BigOperators

variable {K : Type} [CommSemiring K]

private def rawSurvivorValue
    (L : WeightedLanguage K 2) (code : RawInstance)
    (selected : Fin code.constraints.length)
    (assignment : Fin code.variableCount → Fin 2) : K :=
  ((code.constraints.eraseIdx selected.val).map
    (fun item => item.weightAt L code.variableCount assignment)).prod

/-- Redirecting a slot to itself is literally the identity on all
Boolean assignments. -/
theorem mergeAssignmentKeepSlot_self
    (variableCount : ℕ) (vertex : Fin variableCount)
    (assignment : Fin variableCount → Fin 2) :
    mergeAssignmentKeepSlot vertex vertex assignment = assignment := by
  funext current
  by_cases h : current = vertex
  · simp [mergeAssignmentKeepSlot, h]
  · simp [mergeAssignmentKeepSlot, h]

/-- The numeric deletion of a self-equality row preserves the
exact value, even when the foreign label is absent from the target
language. -/
theorem rightEqualityRawMerge_partitionFunction_self
    (foreign original : WeightedLanguage K 2)
    (code : RawInstance)
    (hforeign : code.WellFormed foreign.toIndexedArityFamily)
    (selected : Fin code.constraints.length)
    (vertex : Fin code.variableCount)
    (hsurvivor : ∀ item ∈ code.constraints.eraseIdx selected.val,
      item.WellFormed original.toIndexedArityFamily code.variableCount)
    (hsame : ∀ item ∈ code.constraints.eraseIdx selected.val,
      ∀ assignment : Fin code.variableCount → Fin 2,
        item.weightAt original code.variableCount assignment =
          item.weightAt foreign code.variableCount assignment)
    (hselected : ∀ assignment : Fin code.variableCount → Fin 2,
      (code.constraints.get selected).weightAt foreign
          code.variableCount assignment = (1 : K)) :
    ((code.eraseEqualityKeepSlot selected vertex vertex).denoteWeighted original
      (code.eraseEqualityKeepSlot_wellFormed
        original.toIndexedArityFamily selected vertex vertex hsurvivor)).partitionFunction =
      (code.denoteWeighted foreign hforeign).partitionFunction := by
  classical
  have hpoint (assignment : Fin code.variableCount → Fin 2) :
      ((code.eraseEqualityKeepSlot selected vertex vertex).denoteWeighted original
        (code.eraseEqualityKeepSlot_wellFormed
          original.toIndexedArityFamily selected vertex vertex hsurvivor)).assignmentWeight
            assignment =
        (code.denoteWeighted foreign hforeign).assignmentWeight assignment := by
    rw [RawInstance.assignmentWeight_eq_rawProduct original
      (code.eraseEqualityKeepSlot selected vertex vertex)
      (code.eraseEqualityKeepSlot_wellFormed
        original.toIndexedArityFamily selected vertex vertex hsurvivor) assignment,
      RawInstance.assignmentWeight_eq_rawProduct foreign code hforeign assignment]
    have hprod := List.CommMonoid.mul_prod_eraseIdx
      (l := code.constraints.map
        (fun item => item.weightAt foreign code.variableCount assignment))
      (i := selected.val) (by simp [selected.isLt])
    rw [List.eraseIdx_map, List.getElem_map] at hprod
    have hforeignProduct :
        (code.constraints.map
          (fun item => item.weightAt foreign code.variableCount assignment)).prod =
        rawSurvivorValue foreign code selected assignment := by
      rw [hprod.symm]
      have hs :
          (code.constraints[selected.val]).weightAt foreign
            code.variableCount assignment = 1 := by
        simpa only [List.get_eq_getElem] using hselected assignment
      simp only [hs, one_mul, rawSurvivorValue]
    rw [hforeignProduct]
    simp only [RawInstance.eraseEqualityKeepSlot, List.map_map]
    unfold rawSurvivorValue
    apply congrArg List.prod
    apply List.map_congr_left
    intro item hmem
    change (item.redirectVariable vertex.val vertex.val).weightAt
      original code.variableCount assignment =
        item.weightAt foreign code.variableCount assignment
    rw [item.redirectVariable_weightAt original code.variableCount
      vertex vertex (hsurvivor item hmem) assignment,
      mergeAssignmentKeepSlot_self]
    exact hsame item hmem assignment
  change (∑ assignment : Fin code.variableCount → Fin 2,
      ((code.eraseEqualityKeepSlot selected vertex vertex).denoteWeighted original
        (code.eraseEqualityKeepSlot_wellFormed
          original.toIndexedArityFamily selected vertex vertex hsurvivor)).assignmentWeight
            assignment) =
    ∑ assignment : Fin code.variableCount → Fin 2,
      (code.denoteWeighted foreign hforeign).assignmentWeight assignment
  exact Finset.sum_congr rfl (fun assignment _ => hpoint assignment)

/-- The same self-equality deletion is paid by the dynamic numeric
TM2 writer, with no free-variable correction factor. -/
theorem rightEqualityRawMergeProgram_partitionFunction_self
    (foreign original : WeightedLanguage K 2)
    (code : RawInstance)
    (hforeign : code.WellFormed foreign.toIndexedArityFamily)
    (selected : Fin code.constraints.length)
    (vertex : Fin code.variableCount)
    (hsurvivor : ∀ item ∈ code.constraints.eraseIdx selected.val,
      item.WellFormed original.toIndexedArityFamily code.variableCount)
    (hsame : ∀ item ∈ code.constraints.eraseIdx selected.val,
      ∀ assignment : Fin code.variableCount → Fin 2,
        item.weightAt original code.variableCount assignment =
          item.weightAt foreign code.variableCount assignment)
    (hselected : ∀ assignment : Fin code.variableCount → Fin 2,
      (code.constraints.get selected).weightAt foreign
          code.variableCount assignment = (1 : K)) :
    ((rightEqualityRawMergeProgram.run
        ((selected.val, (vertex.val, vertex.val)), code)).denoteWeighted original
      (by
        rw [rightEqualityRawMergeProgram_checked]
        exact code.eraseEqualityKeepSlot_wellFormed
          original.toIndexedArityFamily selected vertex vertex hsurvivor)).partitionFunction =
      (code.denoteWeighted foreign hforeign).partitionFunction := by
  simpa only [rightEqualityRawMergeProgram_checked] using
    rightEqualityRawMerge_partitionFunction_self foreign original
      code hforeign selected vertex hsurvivor hsame hselected

/-- The self-loop branch needs only the literal EQ₂ row shape and
table, with the same paid numeric program and no factor two. -/
theorem rightEqualityRawMergeProgram_partitionFunction_literalSelf
    (foreign original : WeightedLanguage K 2)
    (code : RawInstance)
    (hforeign : code.WellFormed foreign.toIndexedArityFamily)
    (selected : Fin code.constraints.length)
    (vertex : Fin code.variableCount)
    (hsurvivor : ∀ item ∈ code.constraints.eraseIdx selected.val,
      item.WellFormed original.toIndexedArityFamily code.variableCount)
    (hsame : ∀ item ∈ code.constraints.eraseIdx selected.val,
      ∀ assignment : Fin code.variableCount → Fin 2,
        item.weightAt original code.variableCount assignment =
          item.weightAt foreign code.variableCount assignment)
    (hscope : (code.constraints.get selected).scope =
      [vertex.val, vertex.val])
    (hbinary : foreign.arity
      ⟨(code.constraints.get selected).label,
        (code.constraint_at_well_formed hforeign selected).label_lt⟩ = 2)
    (htable : ∀ bits : Fin 2 → Fin 2,
      foreign.signature
        ⟨(code.constraints.get selected).label,
          (code.constraint_at_well_formed hforeign selected).label_lt⟩
        (fun port => bits (Fin.cast hbinary port)) =
          (if bits 0 = bits 1 then 1 else 0 : K)) :
    ((rightEqualityRawMergeProgram.run
        ((selected.val, (vertex.val, vertex.val)), code)).denoteWeighted original
      (by
        rw [rightEqualityRawMergeProgram_checked]
        exact code.eraseEqualityKeepSlot_wellFormed
          original.toIndexedArityFamily selected vertex vertex hsurvivor)).partitionFunction =
      (code.denoteWeighted foreign hforeign).partitionFunction := by
  apply rightEqualityRawMergeProgram_partitionFunction_self
    foreign original code hforeign selected vertex hsurvivor hsame
  intro assignment
  simpa using RawConstraint.weightAt_binaryEquality foreign
    code.variableCount (code.constraints.get selected)
      vertex vertex (code.constraint_at_well_formed hforeign selected)
        hscope hbinary htable assignment

end SymPlGH.Bridge
