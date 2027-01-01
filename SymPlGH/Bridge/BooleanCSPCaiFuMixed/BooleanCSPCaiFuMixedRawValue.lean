module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRawChecked
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectiveRaw
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPWeightedValue

/-!
# Assignment value of the checked mixed raw substitution

The physical output product splits into retained original-language
records and generated witness records. This is the numeric identity
needed before summing over the witness's internal variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical BigOperators

variable {arity : ℕ}

/-- An original-prefix row has the same exact local weight before
and after adjoining the exceptional symbol. -/
theorem caiFuMixedRaw_ordinaryItem_weightEq
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (item : RawConstraint)
    (hsource : item ∈ input.val.constraints)
    (hnot : item.label ≠ P.palette.right.length)
    (assignment : Fin input.val.variableCount → Fin 2) :
    item.weightAt (languageOfList P.palette.right)
        input.val.variableCount assignment =
      item.weightAt (caiFuMixedSourceLanguage P table)
        input.val.variableCount assignment := by
  have hL : item.WellFormed
      (languageOfList P.palette.right).toIndexedArityFamily
      input.val.variableCount := by
    simpa using caiFuMixedRaw_ordinary_wellFormed
      P table input item hsource hnot 0
  have hM := input.property.constraintWellFormed item hsource
  rw [RawConstraint.weightAt_checked
    (languageOfList P.palette.right)
    input.val.variableCount item hL assignment,
    RawConstraint.weightAt_checked
      (caiFuMixedSourceLanguage P table)
      input.val.variableCount item hM assignment]
  have hlt : item.label < P.palette.right.length := by
    simpa [languageOfList] using hL.label_lt
  have hbound : item.label <
      (P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).length := by
    simpa [caiFuCor710NamedAmbientLanguage, languageOfList] using
      hM.label_lt
  have hget :
      P.palette.right.get ⟨item.label, hlt⟩ =
        (P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).get
          ⟨item.label, hbound⟩ := by
    simp [List.get_eq_getElem, List.getElem_append_left hlt]
  change (P.palette.right.get ⟨item.label, hlt⟩).table
      (fun port => assignment (Encoding.Table.boundedEntry
        item.scope hL.scopeLength hL.variables_lt port)) =
    ((P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).get
      ⟨item.label, hbound⟩).table
        (fun port => assignment (Encoding.Table.boundedEntry
          item.scope hM.scopeLength hM.variables_lt port))
  let bitsL : Fin (P.palette.right.get ⟨item.label, hlt⟩).arity →
      Fin 2 := fun port => assignment (Encoding.Table.boundedEntry
        item.scope hL.scopeLength hL.variables_lt port)
  calc
    _ = ((P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).get
        ⟨item.label, hbound⟩).table
          (bitsL ∘ Fin.cast
            (congrArg (fun sig => sig.arity) hget).symm) :=
        caiFuMixed_signature_cast hget bitsL
    _ = _ := by
      congr 1

/-- A selected physical row has the same local table after
the harmless relabeling to the one-table source label zero. -/
theorem caiFuMixedRaw_selectedItem_weightEq
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (item : RawConstraint)
    (hsource : item ∈ input.val.constraints)
    (hlabel : item.label = P.palette.right.length)
    (assignment : Fin input.val.variableCount → Fin 2) :
    item.weightAt (caiFuMixedSourceLanguage P table)
        input.val.variableCount assignment =
      ({ item with label := 0 } : RawConstraint).weightAt
        (fixedTableLanguage table)
        input.val.variableCount assignment := by
  have hM := input.property.constraintWellFormed item hsource
  have hS := caiFuMixedRaw_selected_wellFormed
    P table input item hsource hlabel
  rw [RawConstraint.weightAt_checked
    (caiFuMixedSourceLanguage P table)
    input.val.variableCount item hM assignment,
    RawConstraint.weightAt_checked
      (fixedTableLanguage table)
      input.val.variableCount { item with label := 0 } hS assignment]
  have hindex :
      (⟨item.label, hM.label_lt⟩ :
        Fin (caiFuMixedSourceLanguage P table).signatureCount) =
        ⟨P.palette.right.length, by
          simp [caiFuCor710NamedAmbientLanguage, languageOfList]⟩ := by
    apply Fin.ext
    exact hlabel
  have hbound : item.label <
      (P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).length := by
    simpa [caiFuCor710NamedAmbientLanguage, languageOfList] using
      hM.label_lt
  have hget :
      (P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).get
          ⟨item.label, hbound⟩ =
        (⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2) := by
    calc
      _ = (P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).get
          ⟨P.palette.right.length, by simp⟩ :=
            congrArg _ hindex
      _ = _ := by
        simp [List.get_eq_getElem, List.getElem_append_right]
  change
    ((P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).get
      ⟨item.label, hbound⟩).table
        (fun port => assignment (Encoding.Table.boundedEntry
          item.scope hM.scopeLength hM.variables_lt port)) =
      table (fun port => assignment (Encoding.Table.boundedEntry
        item.scope hS.scopeLength hS.variables_lt port))
  let bitsM : Fin
      ((P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).get
        ⟨item.label, hbound⟩).arity → Fin 2 :=
    fun port => assignment (Encoding.Table.boundedEntry
      item.scope hM.scopeLength hM.variables_lt port)
  calc
    _ = ((⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)).table
        (bitsM ∘ Fin.cast
          (congrArg (fun sig => sig.arity) hget).symm) :=
        caiFuMixed_signature_cast hget bitsM
    _ = _ := by
      congr 1

/-- The ordinary filtered factor uses the same tables as the original
mixed source language. -/
theorem caiFuMixedRaw_otherRawWeight_eq_source
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (assignment : Fin input.val.variableCount → Fin 2) :
    input.val.otherRawWeight (languageOfList P.palette.right)
        P.palette.right.length assignment =
      input.val.otherRawWeight (caiFuMixedSourceLanguage P table)
        P.palette.right.length assignment := by
  unfold RawInstance.otherRawWeight
  congr 1
  apply List.map_congr_left
  intro item hitem
  obtain ⟨hsource, hnot⟩ := List.mem_filter.mp hitem
  exact caiFuMixedRaw_ordinaryItem_weightEq P table input item
    hsource (of_decide_eq_true hnot) assignment

/-- The selected one-table rows have exactly the original exceptional
raw product at every old-variable assignment. -/
theorem caiFuMixedRaw_selectedProduct_eq_source
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (assignment : Fin input.val.variableCount → Fin 2) :
    (∏ c : Fin
        (caiFuMixedRawSelectedCode P table input).val.constraints.length,
      table (assignment ∘
        (caiFuMixedRawSelectedCode P table input).val.variableAt
          (caiFuMixedRawSelectedCode P table input).property c)) =
      input.val.selectedRawWeight (caiFuMixedSourceLanguage P table)
        P.palette.right.length assignment := by
  let selected := caiFuMixedRawSelectedCode P table input
  have hnative :
      (∏ c : Fin selected.val.constraints.length,
        table (assignment ∘
          selected.val.variableAt selected.property c)) =
      (selected.val.denoteWeighted (fixedTableLanguage table)
        selected.property).assignmentWeight assignment := rfl
  have hraw := RawInstance.assignmentWeight_eq_rawProduct
    (fixedTableLanguage table) selected.val selected.property assignment
  calc
    _ = (selected.val.constraints.map
        (fun item => item.weightAt
          (fixedTableLanguage table) selected.val.variableCount
          assignment)).prod := hnative.trans hraw
    _ = _ := by
      unfold RawInstance.selectedRawWeight
      simp only [selected, caiFuMixedRawSelectedCode_val,
        List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro item hitem
      obtain ⟨hsource, hlabel⟩ := List.mem_filter.mp hitem
      exact (caiFuMixedRaw_selectedItem_weightEq P table input item
        hsource (of_decide_eq_true hlabel) assignment).symm

/-- The mixed writer and the checked selected-witness block allocate
literally the same number of numbered variables. -/
theorem caiFuMixedRawCheckedCode_variableCount_eq_selected
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity) :
    (caiFuMixedRawCheckedCode P table input W).val.variableCount =
      openCSPSubstitutionVariableCount
        (caiFuMixedRawSelectedCode P table input).val W := by
  simp [caiFuMixedRawCheckedCode, rawMixedOpenCSPCode_variableCount,
    openCSPSubstitutionVariableCount, caiFuMixedRawSelectedCode_val]

/-- The checked mixed code has the canonical number of variables. -/
theorem caiFuMixedRawCheckedCode_variableCount_eq_canonical
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity) :
    (caiFuMixedRawCheckedCode P table input W).val.variableCount =
      (openCSPSubstitutionCheckedCode
        (caiFuMixedRawSelectedCode P table input) W).val.variableCount := by
  exact caiFuMixedRawCheckedCode_variableCount_eq_selected
    P table input W

/-- A well-formed physical row keeps the same weight when unused
internal variables are appended to the numeric variable space. -/
theorem rawConstraint_weightAt_extendAssignment
    {K : Type*} [Field K] {d : ℕ}
    (L : WeightedLanguage K d)
    (item : RawConstraint) (oldCount extra : ℕ)
    (hwell : item.WellFormed L.toIndexedArityFamily oldCount)
    (assignment : Fin (oldCount + extra) → Fin d) :
    item.weightAt L (oldCount + extra) assignment =
      item.weightAt L oldCount
        (fun v => assignment (Fin.castAdd extra v)) := by
  let hnew : item.WellFormed L.toIndexedArityFamily
      (oldCount + extra) :=
    { label_lt := hwell.label_lt
      scopeLength := hwell.scopeLength
      variables_lt := by
        intro value hvalue
        exact Nat.lt_add_right extra (hwell.variables_lt value hvalue) }
  rw [RawConstraint.weightAt_checked L (oldCount + extra)
    item hnew assignment,
    RawConstraint.weightAt_checked L oldCount item hwell]
  congr 1

private theorem rawConstraint_weightAt_castCount
    {K : Type*} [Field K] {d : ℕ}
    (L : WeightedLanguage K d) (item : RawConstraint)
    {first second : ℕ} (hcount : first = second)
    (assignment : Fin first → Fin d) :
    item.weightAt L first assignment =
      item.weightAt L second
        (fun v => assignment (Fin.cast hcount.symm v)) := by
  cases hcount
  rfl

/-- The retained ordinary rows depend only on the old source
variables, even though the output allocates witness internals. -/
theorem caiFuMixedRaw_ordinaryProduct_extend
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity)
    (assignment : Fin
      (input.val.variableCount +
        (input.val.constraints.filter
          (fun item => item.label = P.palette.right.length)).length *
          Fintype.card W.Internal) → Fin 2) :
    (((input.val.constraints.filter
      (fun item => item.label ≠ P.palette.right.length)).map
        (fun item => item.weightAt
          (languageOfList P.palette.right)
          (input.val.variableCount +
            (input.val.constraints.filter
              (fun item => item.label = P.palette.right.length)).length *
                Fintype.card W.Internal)
          assignment)).prod) =
      input.val.otherRawWeight (languageOfList P.palette.right)
        P.palette.right.length
        (fun v => assignment (Fin.castAdd _ v)) := by
  unfold RawInstance.otherRawWeight
  congr 1
  apply List.map_congr_left
  intro item hitem
  obtain ⟨hsource, hnot⟩ := List.mem_filter.mp hitem
  have hwell : item.WellFormed
      (languageOfList P.palette.right).toIndexedArityFamily
      input.val.variableCount := by
    simpa using caiFuMixedRaw_ordinary_wellFormed
      P table input item hsource (of_decide_eq_true hnot) 0
  exact rawConstraint_weightAt_extendAssignment
    (languageOfList P.palette.right) item input.val.variableCount
    _ hwell assignment

/-- The generated raw product is the canonical checked witness-block
assignment weight under the exact variable-count cast. -/
theorem caiFuMixedRaw_generatedProduct_eq_checkedWeight
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity)
    (assignment : Fin
      (caiFuMixedRawCheckedCode P table input W).val.variableCount →
        Fin 2) :
    (((openCSPSubstitutionRawCode
      (caiFuMixedRawSelectedCode P table input) W).constraints.map
        (fun item => item.weightAt
          (languageOfList P.palette.right)
          (caiFuMixedRawCheckedCode P table input W).val.variableCount
          assignment)).prod) =
      ((openCSPSubstitutionCheckedCode
        (caiFuMixedRawSelectedCode P table input) W).val.denoteWeighted
          (languageOfList P.palette.right)
          (openCSPSubstitutionCheckedCode
            (caiFuMixedRawSelectedCode P table input) W).property).assignmentWeight
              (fun v => assignment (Fin.cast
                (caiFuMixedRawCheckedCode_variableCount_eq_canonical
                  P table input W).symm v)) := by
  let selected := caiFuMixedRawSelectedCode P table input
  let raw := openCSPSubstitutionRawCode selected W
  have hcount := caiFuMixedRawCheckedCode_variableCount_eq_canonical
    P table input W
  have hraw := RawInstance.assignmentWeight_eq_rawProduct
    (languageOfList P.palette.right)
    (openCSPSubstitutionCheckedCode selected W).val
    (openCSPSubstitutionCheckedCode selected W).property
    (fun v => assignment (Fin.cast hcount.symm v))
  dsimp only [selected] at hraw
  have hmap :
      (((openCSPSubstitutionRawCode
        (caiFuMixedRawSelectedCode P table input) W).constraints.map
          (fun item => item.weightAt
            (languageOfList P.palette.right)
            (caiFuMixedRawCheckedCode P table input W).val.variableCount
            assignment)).prod) =
        (((openCSPSubstitutionCheckedCode
          (caiFuMixedRawSelectedCode P table input) W).val.constraints.map
            (fun item => item.weightAt
              (languageOfList P.palette.right)
              (openCSPSubstitutionCheckedCode
                (caiFuMixedRawSelectedCode P table input) W).val.variableCount
              (fun v => assignment (Fin.cast hcount.symm v)))).prod) := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro item _
    exact rawConstraint_weightAt_castCount
      (languageOfList P.palette.right) item hcount assignment
  exact hmap.trans hraw.symm

/-- Every complete colouring of the checked mixed output factors into
the ordinary physical rows and the canonical selected-witness block. -/
theorem caiFuMixedRawCheckedCode_assignmentWeight
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity)
    (assignment : Fin
      (caiFuMixedRawCheckedCode P table input W).val.variableCount →
        Fin 2) :
    ((caiFuMixedRawCheckedCode P table input W).val.denoteWeighted
      (languageOfList P.palette.right)
      (caiFuMixedRawCheckedCode P table input W).property).assignmentWeight
        assignment =
      (((input.val.constraints.filter
        (fun item => item.label ≠ P.palette.right.length)).map
          (fun item => item.weightAt
            (languageOfList P.palette.right)
            (caiFuMixedRawCheckedCode P table input W).val.variableCount
            assignment)).prod) *
      (((openCSPSubstitutionRawCode
        (caiFuMixedRawSelectedCode P table input) W).constraints.map
          (fun item => item.weightAt
            (languageOfList P.palette.right)
            (caiFuMixedRawCheckedCode P table input W).val.variableCount
            assignment)).prod) := by
  rw [RawInstance.assignmentWeight_eq_rawProduct]
  simp only [caiFuMixedRawCheckedCode,
    rawMixedOpenCSPCode_constraints, List.map_append,
    List.prod_append]
  rw [caiFuMixedRaw_generated_eq_checked P table input W]

/-- Partition value as an explicit physical sum with the ordinary
rows separated from the selected witness copies. -/
theorem caiFuMixedRawCheckedCode_partition_formula
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity) :
    checkedRawCSPPartition (languageOfList P.palette.right)
        (caiFuMixedRawCheckedCode P table input W) =
      ∑ assignment : Fin
          (caiFuMixedRawCheckedCode P table input W).val.variableCount →
            Fin 2,
        (((input.val.constraints.filter
          (fun item => item.label ≠ P.palette.right.length)).map
            (fun item => item.weightAt
              (languageOfList P.palette.right)
              (caiFuMixedRawCheckedCode P table input W).val.variableCount
              assignment)).prod) *
        (((openCSPSubstitutionRawCode
          (caiFuMixedRawSelectedCode P table input) W).constraints.map
            (fun item => item.weightAt
              (languageOfList P.palette.right)
              (caiFuMixedRawCheckedCode P table input W).val.variableCount
              assignment)).prod) := by
  unfold checkedRawCSPPartition
    CSP.WeightedInstance.partitionFunction
  apply Finset.sum_congr rfl
  intro assignment _
  exact caiFuMixedRawCheckedCode_assignmentWeight P table input W
    assignment

/-- The checked mixed numeric query has exactly the original-row
factor times the selected witness boundary values. -/
theorem caiFuMixedRawCheckedCode_partition_weightedFormula
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity) :
    checkedRawCSPPartition (languageOfList P.palette.right)
        (caiFuMixedRawCheckedCode P table input W) =
      ∑ outer : Fin input.val.variableCount → Fin 2,
        input.val.otherRawWeight (languageOfList P.palette.right)
          P.palette.right.length outer *
        ∏ c : Fin
            (caiFuMixedRawSelectedCode P table input).val.constraints.length,
          W.value (outer ∘
            (caiFuMixedRawSelectedCode P table input).val.variableAt
              (caiFuMixedRawSelectedCode P table input).property c) := by
  let selected := caiFuMixedRawSelectedCode P table input
  let output := caiFuMixedRawCheckedCode P table input W
  let ordinary := input.val.otherRawWeight
    (languageOfList P.palette.right) P.palette.right.length
  let hcount : output.val.variableCount =
      openCSPSubstitutionVariableCount selected.val W :=
    caiFuMixedRawCheckedCode_variableCount_eq_selected P table input W
  have hweight := openCSPSubstitutionCheckedCode_weightedValue
    selected W ordinary
  rw [caiFuMixedRawCheckedCode_partition_formula]
  calc
    _ = ∑ assignment : Fin output.val.variableCount → Fin 2,
        ordinary (fun v => assignment (Fin.castAdd _ v)) *
          ((openCSPSubstitutionCheckedCode selected W).val.denoteWeighted
            (languageOfList P.palette.right)
            (openCSPSubstitutionCheckedCode selected W).property).assignmentWeight
                (fun v => assignment (Fin.cast hcount.symm v)) := by
          apply Finset.sum_congr rfl
          intro assignment _
          have hordinary :=
            caiFuMixedRaw_ordinaryProduct_extend P table input W
              assignment
          have hgenerated :=
            caiFuMixedRaw_generatedProduct_eq_checkedWeight
              P table input W assignment
          exact congrArg₂ (fun x y => x * y) hordinary hgenerated
    _ = ∑ assignment : Fin
          (openCSPSubstitutionVariableCount selected.val W) → Fin 2,
        ordinary (fun v => assignment (Fin.castAdd _ v)) *
          ((openCSPSubstitutionCheckedCode selected W).val.denoteWeighted
            (languageOfList P.palette.right)
            (openCSPSubstitutionCheckedCode selected W).property).assignmentWeight
              assignment := by
          let e : (Fin output.val.variableCount → Fin 2) ≃
              (Fin (openCSPSubstitutionVariableCount selected.val W) → Fin 2) :=
            Equiv.arrowCongr (finCongr hcount) (Equiv.refl _)
          refine Finset.sum_equiv e (by intro; simp) ?_
          intro assignment _
          rfl
    _ = _ := by
      exact hweight

/-- The original mixed source itself factors into ordinary and
exceptional raw products at each old-variable assignment. -/
theorem caiFuMixedRaw_source_factorFormula
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    checkedRawCSPPartition (caiFuMixedSourceLanguage P table)
        input =
      ∑ assignment : Fin input.val.variableCount → Fin 2,
        input.val.otherRawWeight (languageOfList P.palette.right)
          P.palette.right.length assignment *
        input.val.selectedRawWeight
          (caiFuMixedSourceLanguage P table)
          P.palette.right.length assignment := by
  unfold checkedRawCSPPartition
    CSP.WeightedInstance.partitionFunction
  change (∑ assignment : Fin input.val.variableCount → Fin 2,
      (input.val.denoteWeighted
        (caiFuMixedSourceLanguage P table)
        input.property).assignmentWeight assignment) = _
  apply Finset.sum_congr rfl
  intro assignment _
  rw [caiFuMixedRaw_otherRawWeight_eq_source]
  have hsource := input.val.assignmentWeight_eq_selectedRaw_other
    (caiFuMixedSourceLanguage P table) input.property
    P.palette.right.length assignment
  rw [hsource]
  ring

/-- Every occurrence of a projectively realized exceptional table
contributes one copy of the same scalar in the checked mixed query. -/
theorem caiFuMixedRawCheckedCode_partition_scaled
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity)
    (scalar : P.K)
    (hW : ∀ bits, W.value bits = scalar * table bits) :
    checkedRawCSPPartition (languageOfList P.palette.right)
        (caiFuMixedRawCheckedCode P table input W) =
      scalar ^
        (caiFuMixedRawSelectedCode P table input).val.constraints.length *
        checkedRawCSPPartition (caiFuMixedSourceLanguage P table)
          input := by
  rw [caiFuMixedRawCheckedCode_partition_weightedFormula]
  let selected := caiFuMixedRawSelectedCode P table input
  have hproduct (assignment : Fin input.val.variableCount → Fin 2) :
      (∏ c : Fin selected.val.constraints.length,
        W.value (assignment ∘
          selected.val.variableAt selected.property c)) =
        scalar ^ selected.val.constraints.length *
          input.val.selectedRawWeight
            (caiFuMixedSourceLanguage P table)
            P.palette.right.length assignment := by
    calc
      _ = ∏ c : Fin selected.val.constraints.length,
          scalar * table (assignment ∘
            selected.val.variableAt selected.property c) := by
          apply Finset.prod_congr rfl
          intro c _
          exact hW _
      _ = scalar ^ selected.val.constraints.length *
            ∏ c : Fin selected.val.constraints.length,
              table (assignment ∘
                selected.val.variableAt selected.property c) := by
          simp [Finset.prod_mul_distrib]
      _ = _ := by
        rw [caiFuMixedRaw_selectedProduct_eq_source]
  calc
    _ = ∑ assignment : Fin input.val.variableCount → Fin 2,
          input.val.otherRawWeight (languageOfList P.palette.right)
            P.palette.right.length assignment *
          (scalar ^ selected.val.constraints.length *
            input.val.selectedRawWeight
              (caiFuMixedSourceLanguage P table)
              P.palette.right.length assignment) := by
            apply Finset.sum_congr rfl
            intro assignment _
            rw [hproduct]
    _ = scalar ^ selected.val.constraints.length *
          ∑ assignment : Fin input.val.variableCount → Fin 2,
            input.val.otherRawWeight (languageOfList P.palette.right)
              P.palette.right.length assignment *
            input.val.selectedRawWeight
              (caiFuMixedSourceLanguage P table)
              P.palette.right.length assignment := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro assignment _
          ring
    _ = _ := by
      rw [← caiFuMixedRaw_source_factorFormula]

end SymPlGH.Bridge
