module

public import SymPlGH.Problem.Nonplanar.NonplanarMixedOpenCSPRawProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRawHost

/-!
# Checked mixed Cai–Fu raw substitution

The exceptional label is the one appended to the fixed right language.
Filtering its physical rows gives a checked one-table source.
This validates the generic raw printer without changing the source
occurrence order or any ordered scope.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

variable {arity : ℕ}

/-- The selected rows of the mixed raw code are well formed. -/
theorem caiFuMixedRaw_selected_wellFormed
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (item : RawConstraint)
    (hitem : item ∈ input.val.constraints)
    (hselected : item.label = P.palette.right.length) :
    ({ item with label := 0 } : RawConstraint).WellFormed
      (fixedTableFamily arity)
      input.val.variableCount := by
  have hw := input.property.constraintWellFormed item hitem
  refine ⟨by simp [fixedTableFamily], ?_, hw.variables_lt⟩
  have hscope := hw.scopeLength
  have hlabel :
      (⟨item.label, hw.label_lt⟩ :
        Fin (caiFuMixedSourceLanguage P table).signatureCount) =
        ⟨P.palette.right.length, by
          simp [caiFuCor710NamedAmbientLanguage, languageOfList]⟩ := by
    apply Fin.ext
    exact hselected
  rw [hlabel] at hscope
  change item.scope.length =
    (P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)])[
      P.palette.right.length].arity at hscope
  simpa [fixedTableFamily, List.getElem_append_right] using hscope

/-- The selected exceptional occurrences form a checked one-table
source with the original variable numbering. -/
noncomputable def caiFuMixedRawSelectedCode
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    RawInstance.CheckedInstance (fixedTableFamily arity) := by
  let code : RawInstance :=
    { variableCount := input.val.variableCount
      constraints := (input.val.constraints.filter
        (fun item => item.label = P.palette.right.length)).map
          (fun item => { item with label := 0 }) }
  refine ⟨code, ?_⟩
  constructor
  intro item hitem
  obtain ⟨sourceItem, hsource, rfl⟩ := List.mem_map.mp hitem
  obtain ⟨hsource, hselected⟩ := List.mem_filter.mp hsource
  exact caiFuMixedRaw_selected_wellFormed P table input sourceItem
    hsource (of_decide_eq_true hselected)

/-- The selected raw code of a checked mixed instance keeps the variable count and only the
    exceptional constraints, relabelled to `0`. -/
@[simp] theorem caiFuMixedRawSelectedCode_val
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    (caiFuMixedRawSelectedCode P table input).val =
      { variableCount := input.val.variableCount
        constraints := (input.val.constraints.filter
          (fun item => item.label = P.palette.right.length)).map
            (fun item => { item with label := 0 }) } := rfl

private theorem rawOpenCSPConstraints_relabel_zero
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L arity)
    (oldCount : ℕ) (items : List RawConstraint) :
    rawOpenCSPConstraints W oldCount
        (items.map fun item => { item with label := 0 }) =
      rawOpenCSPConstraints W oldCount items := by
  simp [rawOpenCSPConstraints, List.mapIdx_eq_ofFn,
    List.getElem_map]
  congr 1

/-- The witness rows printed from the filtered physical word are
exactly the checked canonical substitution rows. -/
theorem caiFuMixedRaw_generated_eq_checked
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity) :
    rawOpenCSPConstraints W input.val.variableCount
        (input.val.constraints.filter
          (fun item => item.label = P.palette.right.length)) =
      (openCSPSubstitutionRawCode
        (caiFuMixedRawSelectedCode P table input) W).constraints := by
  rw [← rawOpenCSPConstraints_relabel_zero W]
  exact rawOpenCSPConstraints_eq_checked
    (caiFuMixedRawSelectedCode P table input) W

/-- The ordinary rows of the mixed raw code are well formed. -/
theorem caiFuMixedRaw_ordinary_wellFormed
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (item : RawConstraint)
    (hitem : item ∈ input.val.constraints)
    (hnot : item.label ≠ P.palette.right.length)
    (extra : ℕ) :
    item.WellFormed (languageOfList P.palette.right).toIndexedArityFamily
      (input.val.variableCount + extra) := by
  have hw := input.property.constraintWellFormed item hitem
  have hbound : item.label < P.palette.right.length + 1 := by
    simpa [caiFuCor710NamedAmbientLanguage, languageOfList] using
      hw.label_lt
  have hlt : item.label < P.palette.right.length := by omega
  have hbound' : item.label <
      (P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).length := by
    simpa using hbound
  refine ⟨by simpa [languageOfList] using hlt, ?_, ?_⟩
  · have hscope := hw.scopeLength
    change item.scope.length =
      ((P.palette.right ++ [(⟨arity, table⟩ : SymPlGH.Statement.Signature P.K 2)]).get
        ⟨item.label, hbound'⟩).arity at hscope
    change item.scope.length =
      (P.palette.right.get ⟨item.label, hlt⟩).arity
    simpa [List.get_eq_getElem, List.getElem_append_left hlt]
      using hscope
  · intro value hvalue
    exact Nat.lt_add_right extra (hw.variables_lt value hvalue)

/-- The mixed raw printer returns a checked code over the original
fixed right language. The appended label is absent. -/
theorem caiFuMixedRawCode_wellFormed
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity) :
    (rawMixedOpenCSPCode P.palette.right.length W input.val).WellFormed
      (languageOfList P.palette.right).toIndexedArityFamily := by
  constructor
  intro item hitem
  simp only [rawMixedOpenCSPCode_constraints,
    List.mem_append] at hitem
  rcases hitem with hordinary | hgenerated
  · obtain ⟨hsource, hnot⟩ := List.mem_filter.mp hordinary
    exact caiFuMixedRaw_ordinary_wellFormed P table input item
      hsource (of_decide_eq_true hnot)
      ((input.val.constraints.filter
        (fun item => item.label = P.palette.right.length)).length *
          Fintype.card W.Internal)
  · rw [caiFuMixedRaw_generated_eq_checked P table input W]
      at hgenerated
    have hw := (openCSPSubstitutionRawCode_wellFormed
      (caiFuMixedRawSelectedCode P table input) W).constraintWellFormed
      item hgenerated
    simpa [openCSPSubstitutionRawCode,
      openCSPSubstitutionVariableCount,
      caiFuMixedRawSelectedCode_val] using hw

/-- A checked fixed-language output code for the mixed source. -/
noncomputable def caiFuMixedRawCheckedCode
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) arity) :
    CheckedRawCSP (languageOfList P.palette.right) :=
  ⟨rawMixedOpenCSPCode P.palette.right.length W input.val,
    caiFuMixedRawCode_wellFormed P table input W⟩

/-- One standard-TM2 translation from the mixed fixed-language code
to the original fixed right language. -/
noncomputable def caiFuMixedRawCheckedProgram
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) arity) :
    Program
      (CheckedRawCSP (caiFuMixedSourceLanguage P table))
      (CheckedRawCSP (languageOfList P.palette.right))
      (RawInstance.checkedComplexityBitEncoding
        (caiFuMixedSourceLanguage P table).toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (languageOfList P.palette.right).toIndexedArityFamily) := by
  have hpoly : PolytimeComputable
      (RawInstance.checkedComplexityBitEncoding
        (caiFuMixedSourceLanguage P table).toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (languageOfList P.palette.right).toIndexedArityFamily)
      (fun input => caiFuMixedRawCheckedCode P table input W) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        CheckedRawCSP (caiFuMixedSourceLanguage P table) => input.val)
      (function := fun input =>
        caiFuMixedRawCheckedCode P table input W)
      (raw := (rawMixedOpenCSPCodeProgram
        P.palette.right.length W).polytime)
    · intro _
      rfl
    · intro input
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The mixed raw checked program computes the checked mixed code. -/
@[simp] theorem caiFuMixedRawCheckedProgram_run
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) arity)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    (caiFuMixedRawCheckedProgram P table W).run input =
      caiFuMixedRawCheckedCode P table input W := rfl

end SymPlGH.Bridge
