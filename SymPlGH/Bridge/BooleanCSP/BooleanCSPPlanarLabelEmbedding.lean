module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarTablewiseScale
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding

/-!
# Fixed-language label embeddings on numeric CSP codes

A fixed map between finite CSP languages preserves ordered local
tables when each target row has the source row's arity and values.
The numeric constraint labels change, while variable counts, scopes,
and ordered incidence geometry remain the same.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- An arity- and table-preserving embedding of one fixed finite CSP
language into another. Distinct source labels may share one target
label. -/
structure CSPFixedLabelEmbedding
    {K : Type} [Field K]
    (source target : WeightedLanguage K 2) where
  label : Fin source.signatureCount → Fin target.signatureCount
  arity_eq : ∀ index,
    target.arity (label index) = source.arity index
  table_eq : ∀ index
      (bits : Fin (source.arity index) → Fin 2),
    target.signature (label index)
      (bits ∘ Fin.cast (arity_eq index)) =
        source.signature index bits

private theorem languageSignature_cast_label_eq
    {K : Type} [Field K]
    (language : WeightedLanguage K 2)
    {arity : ℕ}
    {first second : Fin language.signatureCount}
    (heq : first = second)
    (hfirst : language.arity first = arity)
    (hsecond : language.arity second = arity)
    (bits : Fin arity → Fin 2) :
    language.signature first (bits ∘ Fin.cast hfirst) =
      language.signature second (bits ∘ Fin.cast hsecond) := by
  cases heq
  rfl

/-- A total numeric label map with an arbitrary fallback on invalid
source labels. Only valid labels occur in certified inputs. -/
def CSPFixedLabelEmbedding.numericLabel
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (number : ℕ) : ℕ :=
  if h : number < source.signatureCount then
    (embedding.label ⟨number, h⟩).val else 0

/-- The numeric label map agrees with the label embedding on valid labels. -/
@[simp] theorem CSPFixedLabelEmbedding.numericLabel_valid
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (index : Fin source.signatureCount) :
    embedding.numericLabel index.val =
      (embedding.label index).val := by
  simp [CSPFixedLabelEmbedding.numericLabel, index.isLt]

/-- Relabel one physical constraint occurrence without moving or
reordering any of its ports. -/
def CSPFixedLabelEmbedding.mapConstraint
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (item : RawConstraint) : RawConstraint where
  label := embedding.numericLabel item.label
  scope := item.scope

/-- Relabel all constraint occurrences, preserving the variable
count and their physical order. -/
def CSPFixedLabelEmbedding.mapCode
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (code : RawInstance) : RawInstance where
  variableCount := code.variableCount
  constraints := code.constraints.map embedding.mapConstraint

/-- Mapping the labels keeps the number of variables. -/
@[simp] theorem CSPFixedLabelEmbedding.mapCode_variableCount
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (code : RawInstance) :
    (embedding.mapCode code).variableCount = code.variableCount := rfl

/-- Mapping the labels maps each constraint. -/
@[simp] theorem CSPFixedLabelEmbedding.mapCode_constraints
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (code : RawInstance) :
    (embedding.mapCode code).constraints =
      code.constraints.map embedding.mapConstraint := rfl

/-- Local shape validity survives the fixed arity-preserving map. -/
theorem CSPFixedLabelEmbedding.mapConstraint_wellFormed
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (item : RawConstraint) (variableCount : ℕ)
    (hitem : item.WellFormed source.toIndexedArityFamily
      variableCount) :
    (embedding.mapConstraint item).WellFormed
      target.toIndexedArityFamily variableCount := by
  let index : Fin source.signatureCount :=
    ⟨item.label, hitem.label_lt⟩
  have hlabel : (embedding.mapConstraint item).label =
      (embedding.label index).val := by
    simpa [CSPFixedLabelEmbedding.mapConstraint, index] using
      embedding.numericLabel_valid index
  refine ⟨?_, ?_, ?_⟩
  · rw [hlabel]
    exact (embedding.label index).isLt
  · change item.scope.length =
      target.arity ⟨(embedding.mapConstraint item).label, _⟩
    have heq :
        (⟨(embedding.mapConstraint item).label, by
          rw [hlabel]; exact (embedding.label index).isLt⟩ :
          Fin target.signatureCount) = embedding.label index :=
      Fin.ext hlabel
    rw [heq, embedding.arity_eq]
    exact hitem.scopeLength
  · exact hitem.variables_lt

/-- The entire labelled numeric code remains well formed. -/
theorem CSPFixedLabelEmbedding.mapCode_wellFormed
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (code : RawInstance)
    (hwell : code.WellFormed source.toIndexedArityFamily) :
    (embedding.mapCode code).WellFormed
      target.toIndexedArityFamily := by
  refine ⟨?_⟩
  intro item hmem
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hmem
  exact embedding.mapConstraint_wellFormed old code.variableCount
    (hwell.constraintWellFormed old hold)

/-- Mapping the labels keeps the scope occurrences. -/
@[simp] theorem CSPFixedLabelEmbedding.mapCode_scopeOccurrenceRow
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (code : RawInstance) :
    (embedding.mapCode code).scopeOccurrenceRow =
      code.scopeOccurrenceRow := by
  simp [RawInstance.scopeOccurrenceRow,
    CSPFixedLabelEmbedding.mapCode,
    CSPFixedLabelEmbedding.mapConstraint,
    List.flatMap_map]

/-- Relabeling preserves the exact accepted physical variable
rotation check because it preserves every source scope occurrence. -/
theorem CSPFixedLabelEmbedding.mapCode_rotationAccepted
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (code : RawInstance) (rows : List (List ℕ)) :
    physicalRawRotationValidityProgram.run
        (embedding.mapCode code, rows) = true ↔
      physicalRawRotationValidityProgram.run
        (code, rows) = true := by
  rw [physicalRawRotationValidityProgram_eq_true_iff,
    physicalRawRotationValidityProgram_eq_true_iff]
  simp only [embedding.mapCode_variableCount,
    embedding.mapCode_scopeOccurrenceRow]

/-- One physical constraint has exactly the same local weight after
embedding its label in the larger fixed language. -/
theorem CSPFixedLabelEmbedding.mapConstraint_weightAt
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (item : RawConstraint) (variableCount : ℕ)
    (hitem : item.WellFormed source.toIndexedArityFamily
      variableCount)
    (assignment : Fin variableCount → Fin 2) :
    (embedding.mapConstraint item).weightAt target variableCount
        assignment =
      item.weightAt source variableCount assignment := by
  let index : Fin source.signatureCount :=
    ⟨item.label, hitem.label_lt⟩
  have hmap := embedding.mapConstraint_wellFormed
    item variableCount hitem
  rw [RawConstraint.weightAt_checked target variableCount
      (embedding.mapConstraint item) hmap assignment,
    RawConstraint.weightAt_checked source variableCount
      item hitem assignment]
  have hlabel :
      (⟨(embedding.mapConstraint item).label, hmap.label_lt⟩ :
          Fin target.signatureCount) = embedding.label index := by
    apply Fin.ext
    exact embedding.numericLabel_valid index
  let bits : Fin (source.arity index) → Fin 2 :=
    fun port => assignment
      (Encoding.Table.boundedEntry item.scope
        hitem.scopeLength hitem.variables_lt port)
  have harity :
      target.arity
        ⟨(embedding.mapConstraint item).label, hmap.label_lt⟩ =
          source.arity index := by
    simpa only [hlabel] using embedding.arity_eq index
  have hbits :
      (fun port : Fin
        (target.arity
          ⟨(embedding.mapConstraint item).label,
            hmap.label_lt⟩) =>
        assignment
          (Encoding.Table.boundedEntry
            (embedding.mapConstraint item).scope
            hmap.scopeLength hmap.variables_lt port)) =
        bits ∘ Fin.cast harity := by
    funext port
    apply congrArg assignment
    apply Fin.ext
    change Encoding.Table.entry item.scope hmap.scopeLength port =
      Encoding.Table.entry item.scope hitem.scopeLength
        (Fin.cast harity port)
    simp [Encoding.Table.entry, Fin.val_cast]
  rw [hbits]
  exact (languageSignature_cast_label_eq target hlabel
    harity (embedding.arity_eq index) bits).trans
      (embedding.table_eq index bits)

/-- Numeric label embedding preserves every assignment's exact
weight, including repeated variables, nullary constraints, and
isolated variables. -/
theorem CSPFixedLabelEmbedding.mapCode_assignmentWeight
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (code : RawInstance)
    (hwell : code.WellFormed source.toIndexedArityFamily)
    (assignment : Fin code.variableCount → Fin 2) :
    ((embedding.mapCode code).denoteWeighted target
      (embedding.mapCode_wellFormed code hwell)).assignmentWeight
        assignment =
      (code.denoteWeighted source hwell).assignmentWeight
        assignment := by
  calc
    _ = ((embedding.mapCode code).constraints.map
        (fun item => item.weightAt target
          (embedding.mapCode code).variableCount assignment)).prod :=
      RawInstance.assignmentWeight_eq_rawProduct target
        (embedding.mapCode code)
        (embedding.mapCode_wellFormed code hwell) assignment
    _ = (code.constraints.map
        (fun item => item.weightAt source code.variableCount
          assignment)).prod := by
      simp only [CSPFixedLabelEmbedding.mapCode_constraints,
        List.map_map, Function.comp_def,
        CSPFixedLabelEmbedding.mapCode_variableCount]
      congr 1
      apply List.map_congr_left
      intro item hmem
      exact embedding.mapConstraint_weightAt item code.variableCount
        (hwell.constraintWellFormed item hmem) assignment
    _ = (code.denoteWeighted source hwell).assignmentWeight
        assignment :=
      (RawInstance.assignmentWeight_eq_rawProduct source code
        hwell assignment).symm

/-- The value of a complete numeric CSP is unchanged by a fixed
arity- and table-preserving label embedding. -/
theorem CSPFixedLabelEmbedding.mapCode_partitionFunction
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (code : RawInstance)
    (hwell : code.WellFormed source.toIndexedArityFamily) :
    ((embedding.mapCode code).denoteWeighted target
      (embedding.mapCode_wellFormed code hwell)).partitionFunction =
      (code.denoteWeighted source hwell).partitionFunction := by
  unfold WeightedInstance.partitionFunction
  apply Finset.sum_congr rfl
  intro assignment _
  exact embedding.mapCode_assignmentWeight code hwell assignment

/-- Re-certify the unchanged complete planar incidence code after a
fixed-language numeric label embedding. The only changed stored
fields are the constraint label numbers. -/
noncomputable def CSPFixedLabelEmbedding.mapPlanarSource
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (input : FixedLanguageRawPlanarIncidenceSource P source) :
    FixedLanguageRawPlanarIncidenceSource P target := by
  let code := input.val.1
  let raw := input.val.2
  let mapped := embedding.mapCode code
  have hwell : mapped.WellFormed target.toIndexedArityFamily :=
    embedding.mapCode_wellFormed code input.property.wellFormed
  have hinc := input.incidence_counts P source
  have hzeroLeft : ∀ row ∈ raw.left, row.label = 0 := by
    change ∀ row ∈ input.val.2.left, row.label = 0
    rw [input.code_eq_embedding P source]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl
  have hzeroRight : ∀ row ∈ raw.right, row.label = 0 := by
    change ∀ row ∈ input.val.2.right, row.label = 0
    rw [input.code_eq_embedding P source]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl
  have hmajor : (sidePorts raw.right).map Fin.val =
      List.range raw.edgeCount := by
    have hh := input.source_right_port_word P source
    simpa [sidePorts, List.flatMap_def, List.map_flatten,
      List.map_map, Function.comp_def] using hh
  have harities : raw.right.map (fun row => row.ports.length) =
      mapped.constraints.map (fun item => item.scope.length) := by
    simpa [mapped, code, raw, CSPFixedLabelEmbedding.mapCode,
      CSPFixedLabelEmbedding.mapConstraint, List.map_map,
      Function.comp_def]
      using input.rightPortCounts_eq_scopeLengths P source
  have haccepted : physicalRawRotationValidityProgram.run
      (mapped, raw.left.map (fun row => row.ports.map Fin.val)) =
        true := by
    apply (embedding.mapCode_rotationAccepted code _).mpr
    have hh := input.property.rotationAccepted
    rw [rawIncidenceCSPPhysicalWordProgram_run] at hh
    exact hh
  exact ⟨(mapped, raw),
    rawPlanarIncidenceValid_of_rightMajor P target
      mapped hwell raw hinc.1 hinc.2
      hzeroLeft hzeroRight hmajor harities haccepted
      (input.code_is_plane P source)⟩

/-- Mapping a planar source maps its code and keeps its geometry. -/
@[simp] theorem CSPFixedLabelEmbedding.mapPlanarSource_val
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (input : FixedLanguageRawPlanarIncidenceSource P source) :
    (embedding.mapPlanarSource P input).val =
      (embedding.mapCode input.val.1, input.val.2) := rfl

/-- The mapped encoded planar source has exactly the original CSP
partition value. -/
theorem CSPFixedLabelEmbedding.mapPlanarSource_value
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (input : FixedLanguageRawPlanarIncidenceSource P source) :
    fixedLanguageRawPlanarIncidenceCSPValue P target
        (embedding.mapPlanarSource P input) =
      fixedLanguageRawPlanarIncidenceCSPValue P source input := by
  exact embedding.mapCode_partitionFunction input.val.1
    input.property.wellFormed

end SymPlGH.Bridge
