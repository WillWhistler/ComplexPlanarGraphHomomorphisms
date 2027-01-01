module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryDressedSourceValue
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafSites
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Costed numeric rows for selected unary leaves

The first pass selects the original binary rows. The second selects only
the unary rows added in the first pass. Each pass appends one singleton
unary constraint at every selected ordered port. This prints zero, one,
or two copies of the original unary at each binary port while retaining
all original right rows and their edge numbers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuSymmetricBinaryLeafRows := natBitEncoding
abbrev LN_booleanCSPCaiFuSymmetricBinaryLeafRows := listBitEncoding N_booleanCSPCaiFuSymmetricBinaryLeafRows
abbrev C_booleanCSPCaiFuSymmetricBinaryLeafRows := RawConstraint.bitEncoding
abbrev BooleanCSPCaiFuSymmetricBinaryLeafRows.LC := listBitEncoding C_booleanCSPCaiFuSymmetricBinaryLeafRows
open BooleanCSPCaiFuSymmetricBinaryLeafRows
abbrev BooleanCSPCaiFuSymmetricBinaryLeafRows.Raw := RawInstance.complexityBitEncoding

/-- One new unary row for each ordered port of the selected row. -/
def caiFuBinarySelectedUnaryRows
    (newLabel : ℕ) (item : RawConstraint) : List RawConstraint :=
  item.scope.map fun value =>
    { label := newLabel, scope := [value] }

/-- A selected constraint gets one unary row per scope entry. -/
@[simp] theorem caiFuBinarySelectedUnaryRows_length
    (newLabel : ℕ) (item : RawConstraint) :
    (caiFuBinarySelectedUnaryRows newLabel item).length =
      item.scope.length := by
  simp [caiFuBinarySelectedUnaryRows]

/-- Appended unary scopes copy the selected ordered occurrence word. -/
theorem caiFuBinarySelectedUnaryRows_scopeOccurrence
    (newLabel : ℕ) (item : RawConstraint) :
    (caiFuBinarySelectedUnaryRows newLabel item).flatMap
        RawConstraint.scope = item.scope := by
  simp [caiFuBinarySelectedUnaryRows, List.flatMap_map]

/-- Retain every old constraint, then append one unary for each port
of every row carrying `selectedLabel`. -/
def caiFuBinarySelectedUnaryRawStep
    (selectedLabel newLabel : ℕ) (code : RawInstance) : RawInstance where
  variableCount := code.variableCount
  constraints := code.constraints ++
    (code.constraints.filter fun item =>
      item.label = selectedLabel).flatMap
        (caiFuBinarySelectedUnaryRows newLabel)

/-- The selected unary step keeps the number of variables. -/
@[simp] theorem caiFuBinarySelectedUnaryRawStep_variableCount
    (selectedLabel newLabel : ℕ) (code : RawInstance) :
    (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel code).variableCount =
      code.variableCount := rfl

/-- The new rows reproduce precisely the selected source ports, after
the old source occurrence word. -/
theorem caiFuBinarySelectedUnaryRawStep_scopeOccurrenceRow
    (selectedLabel newLabel : ℕ) (code : RawInstance) :
    (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel code).scopeOccurrenceRow =
      code.scopeOccurrenceRow ++
        ((code.constraints.filter fun item =>
          item.label = selectedLabel).flatMap RawConstraint.scope) := by
  simp only [caiFuBinarySelectedUnaryRawStep,
    RawInstance.scopeOccurrenceRow, List.flatMap_append]
  rw [List.flatMap_assoc]
  simp only [caiFuBinarySelectedUnaryRows_scopeOccurrence]

/-- The right row arities are the original arities followed by one
unary row for each selected port. -/
theorem caiFuBinarySelectedUnaryRawStep_scopeLengths
    (selectedLabel newLabel : ℕ) (code : RawInstance) :
    (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel code).constraints.map
        (fun item => item.scope.length) =
      code.constraints.map (fun item => item.scope.length) ++
        List.replicate
          ((code.constraints.filter fun item =>
            item.label = selectedLabel).flatMap RawConstraint.scope).length 1 := by
  have hblock (item : RawConstraint) :
      (caiFuBinarySelectedUnaryRows newLabel item).map
          (fun row => row.scope.length) =
        List.replicate item.scope.length 1 := by
    simp [caiFuBinarySelectedUnaryRows,
      List.map_map, Function.comp_def]
  have haux (items : List RawConstraint) :
      (items.flatMap (caiFuBinarySelectedUnaryRows newLabel)).map
          (fun row => row.scope.length) =
        List.replicate (items.flatMap RawConstraint.scope).length 1 := by
    induction items with
    | nil => rfl
    | cons item rest ih =>
        simp only [List.flatMap_cons, List.map_append,
          List.length_append, List.replicate_add]
        rw [hblock, ih]
  simp only [caiFuBinarySelectedUnaryRawStep, List.map_append]
  exact congrArg (List.append (code.constraints.map
    (fun item => item.scope.length)))
      (haux (code.constraints.filter fun item =>
        item.label = selectedLabel))

/-- The two right signatures available to the physical printer. The
second is the one original projective unary `s[1,b]`. -/
def caiFuBinaryNamedUnaryLanguage {K : Type} [Field K]
    (x y z scalar b : K) : WeightedLanguage K 2 :=
  languageOfList
    [{ arity := 2,
       table := fun bits =>
         caiFuSymmetricBinaryMatrix x y z (bits 0) (bits 1) },
     { arity := 1,
       table := fun bits =>
         scalar * (if bits 0 = 0 then 1 else b) }]

/-- A selected leaf rewrite preserves well-formedness whenever all
old rows are valid in the target and its new label is unary. -/
theorem caiFuBinarySelectedUnaryRawStep_wellFormed
    {K : Type} [Field K]
    (language : WeightedLanguage K 2)
    (selectedLabel newLabel : ℕ) (code : RawInstance)
    (hold : ∀ item ∈ code.constraints,
      item.WellFormed language.toIndexedArityFamily
        code.variableCount)
    (hnew : newLabel < language.signatureCount)
    (harity : language.arity ⟨newLabel, hnew⟩ = 1) :
    (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel code).WellFormed
      language.toIndexedArityFamily := by
  constructor
  intro item hitem
  simp only [caiFuBinarySelectedUnaryRawStep,
    List.mem_append] at hitem
  rcases hitem with hitem | hitem
  · exact hold item hitem
  obtain ⟨old, holdSelected, hrow⟩ := List.mem_flatMap.mp hitem
  obtain ⟨value, hvalue, heq⟩ := List.mem_map.mp hrow
  subst item
  have holdOld : old ∈ code.constraints :=
    List.mem_of_mem_filter holdSelected
  refine ⟨hnew, ?_, ?_⟩
  · simp [harity]
  · intro candidate hcandidate
    have hvar : candidate = value := by
      simpa using hcandidate
    subst candidate
    exact (hold old holdOld).variables_lt value hvalue

/-- One leaf per port maps any one-binary-label source to the exact
two-label target shape. Matrix values are handled by the separate
source-value theorem. -/
theorem caiFuBinarySelectedUnaryRawStep_matrix_wellFormed
    {K : Type} [Field K]
    (M : Fin 2 → Fin 2 → K)
    (x y z scalar b : K) (code : RawInstance)
    (selectedLabel : ℕ)
    (hwell : code.WellFormed
      (SymPlGH.Problem.GraphMatrix.matrixLanguage M).toIndexedArityFamily) :
    (caiFuBinarySelectedUnaryRawStep selectedLabel 1 code).WellFormed
      (caiFuBinaryNamedUnaryLanguage x y z scalar b).toIndexedArityFamily := by
  apply caiFuBinarySelectedUnaryRawStep_wellFormed
    (caiFuBinaryNamedUnaryLanguage x y z scalar b) selectedLabel 1 code
  · intro item hitem
    have hold := hwell.constraintWellFormed item hitem
    have hlabel : item.label = 0 := by
      have hlt := hold.label_lt
      simp [SymPlGH.Problem.GraphMatrix.matrixLanguage] at hlt
      omega
    refine ⟨?_, ?_, hold.variables_lt⟩
    · simp [caiFuBinaryNamedUnaryLanguage, hlabel]
    · have hscope : item.scope.length = 2 := by
        simpa [SymPlGH.Problem.GraphMatrix.matrixLanguage,
          hlabel] using hold.scopeLength
      simpa [caiFuBinaryNamedUnaryLanguage, hlabel] using hscope
  · simp [caiFuBinaryNamedUnaryLanguage]
  · simp [caiFuBinaryNamedUnaryLanguage]

noncomputable def caiFuBinaryUnaryRowFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint
      (prodBitEncoding N_booleanCSPCaiFuSymmetricBinaryLeafRows LN_booleanCSPCaiFuSymmetricBinaryLeafRows) C_booleanCSPCaiFuSymmetricBinaryLeafRows := by
  have hpoly : PolytimeComputable (prodBitEncoding N_booleanCSPCaiFuSymmetricBinaryLeafRows LN_booleanCSPCaiFuSymmetricBinaryLeafRows) C_booleanCSPCaiFuSymmetricBinaryLeafRows
      RawConstraint.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity (prodBitEncoding N_booleanCSPCaiFuSymmetricBinaryLeafRows LN_booleanCSPCaiFuSymmetricBinaryLeafRows)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawConstraint.deserialise hpoly

/-- Costed singleton constraint at one selected numeric port. -/
noncomputable def caiFuBinaryUnaryAtPortProgram
    (newLabel : ℕ) : Program ℕ RawConstraint N_booleanCSPCaiFuSymmetricBinaryLeafRows C_booleanCSPCaiFuSymmetricBinaryLeafRows := by
  let singleton := singletonFramedList N_booleanCSPCaiFuSymmetricBinaryLeafRows
  let fields := (constant N_booleanCSPCaiFuSymmetricBinaryLeafRows N_booleanCSPCaiFuSymmetricBinaryLeafRows newLabel).fanout singleton
  exact caiFuBinaryUnaryRowFromFieldsProgram.comp fields

/-- The unary-at-port program writes the unary constraint with the new label on the value. -/
@[simp] theorem caiFuBinaryUnaryAtPortProgram_run
    (newLabel value : ℕ) :
    (caiFuBinaryUnaryAtPortProgram newLabel).run value =
      { label := newLabel, scope := [value] } := by
  simp [caiFuBinaryUnaryAtPortProgram,
    caiFuBinaryUnaryRowFromFieldsProgram,
    RawConstraint.deserialise]

/-- The complete selected row block is a standard TM2 map over its
framed source scope, so it remains costed for arbitrary row arity. -/
noncomputable def caiFuBinarySelectedUnaryRowsProgram
    (newLabel : ℕ) : Program RawConstraint (List RawConstraint) C_booleanCSPCaiFuSymmetricBinaryLeafRows LC :=
  (mapFramedList (caiFuBinaryUnaryAtPortProgram newLabel)).comp
    RawConstraint.scopeProgram

/-- The selected unary rows program computes the unary rows of a constraint. -/
@[simp] theorem caiFuBinarySelectedUnaryRowsProgram_run
    (newLabel : ℕ) (item : RawConstraint) :
    (caiFuBinarySelectedUnaryRowsProgram newLabel).run item =
      caiFuBinarySelectedUnaryRows newLabel item := by
  simp [caiFuBinarySelectedUnaryRowsProgram,
    caiFuBinarySelectedUnaryRows]

/-- One costed numeric pass appends selected port-unary rows while
keeping old rows in their original order. -/
noncomputable def caiFuBinarySelectedUnaryRawStepProgram
    (selectedLabel newLabel : ℕ) : Program RawInstance RawInstance Raw Raw := by
  let rows := RawInstance.constraintsFrameProgram
  let selected := equal.comp
    (RawConstraint.labelProgram.fanout
      (constant C_booleanCSPCaiFuSymmetricBinaryLeafRows N_booleanCSPCaiFuSymmetricBinaryLeafRows selectedLabel))
  let selectedRows := (filterFramedList selected).comp rows
  let newRows := (flattenFramedList C_booleanCSPCaiFuSymmetricBinaryLeafRows).comp
    ((mapFramedList
      (caiFuBinarySelectedUnaryRowsProgram newLabel)).comp
        selectedRows)
  let allRows := (appendFramedList C_booleanCSPCaiFuSymmetricBinaryLeafRows).comp
    (rows.fanout newRows)
  let fields := RawInstance.variableCountUnaryProgram.fanout allRows
  have hpoly : PolytimeComputable
      (prodBitEncoding unaryNatBitEncoding LC) Raw
      RawInstance.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawInstance.deserialise)
      (raw := (Program.identity
        (prodBitEncoding unaryNatBitEncoding LC)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact (Program.ofPolytime _ _ RawInstance.deserialise hpoly).comp
    fields

/-- The selected unary raw step program computes one raw step. -/
@[simp] theorem caiFuBinarySelectedUnaryRawStepProgram_run
    (selectedLabel newLabel : ℕ) (code : RawInstance) :
    (caiFuBinarySelectedUnaryRawStepProgram selectedLabel newLabel).run code =
      caiFuBinarySelectedUnaryRawStep selectedLabel newLabel code := by
  apply RawInstance.ext
  · simp [caiFuBinarySelectedUnaryRawStepProgram,
      caiFuBinarySelectedUnaryRawStep, RawInstance.deserialise]
  · simp [caiFuBinarySelectedUnaryRawStepProgram,
      caiFuBinarySelectedUnaryRawStep, RawInstance.deserialise]
    have hpred :
        (equal.comp (RawConstraint.labelProgram.fanout
          (constant C_booleanCSPCaiFuSymmetricBinaryLeafRows N_booleanCSPCaiFuSymmetricBinaryLeafRows selectedLabel))).run =
        fun item : RawConstraint => decide (item.label = selectedLabel) := by
      funext item
      simp
    rw [hpred]
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro item _
    exact caiFuBinarySelectedUnaryRowsProgram_run newLabel item

end SymPlGH.Bridge
