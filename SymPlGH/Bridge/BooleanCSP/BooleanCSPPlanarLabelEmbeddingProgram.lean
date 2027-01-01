module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarLabelEmbedding
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Costed fixed-language label embedding on encoded planar CSP

The fixed finite label map is compiled as a framed-list lookup. One
standard two-tape machine rewrites each numeric constraint label,
copies every ordered scope and the complete planar RawCode, and
recertifies the target source. Its oracle answer needs no correction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev N_booleanCSPPlanarLabelEmbeddingProgram := natBitEncoding
abbrev LN_booleanCSPPlanarLabelEmbeddingProgram := listBitEncoding N_booleanCSPPlanarLabelEmbeddingProgram
abbrev C_booleanCSPPlanarLabelEmbeddingProgram := RawConstraint.bitEncoding
abbrev BooleanCSPPlanarLabelEmbeddingProgram.LC := listBitEncoding C_booleanCSPPlanarLabelEmbeddingProgram
open BooleanCSPPlanarLabelEmbeddingProgram
abbrev BooleanCSPPlanarLabelEmbeddingProgram.Raw := RawInstance.complexityBitEncoding
abbrev BooleanCSPPlanarLabelEmbeddingProgram.SourceBits :=
  prodBitEncoding Raw rawCodeBitEncoding

/-- The fixed finite numeric lookup table for target language labels. -/
def CSPFixedLabelEmbedding.labelTable
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target) : List ℕ :=
  List.ofFn fun index : Fin source.signatureCount =>
    (embedding.label index).val

/-- A costed numeric lookup uses zero only on invalid source labels. -/
noncomputable def CSPFixedLabelEmbedding.numericLabelProgram
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target) :
    Program ℕ ℕ N_booleanCSPPlanarLabelEmbeddingProgram N_booleanCSPPlanarLabelEmbeddingProgram :=
  (selectFramedListGetD N_booleanCSPPlanarLabelEmbeddingProgram 0).comp
    ((Program.identity N_booleanCSPPlanarLabelEmbeddingProgram).fanout
      (constant N_booleanCSPPlanarLabelEmbeddingProgram LN_booleanCSPPlanarLabelEmbeddingProgram embedding.labelTable))

/-- The numeric label program computes the numeric label map. -/
@[simp] theorem CSPFixedLabelEmbedding.numericLabelProgram_run
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (number : ℕ) :
    embedding.numericLabelProgram.run number =
      embedding.numericLabel number := by
  simp only [CSPFixedLabelEmbedding.numericLabelProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, constant_run,
    selectFramedListGetD_run]
  by_cases h : number < source.signatureCount
  · simp [CSPFixedLabelEmbedding.numericLabel,
      CSPFixedLabelEmbedding.labelTable, h]
  · simp [CSPFixedLabelEmbedding.numericLabel,
      CSPFixedLabelEmbedding.labelTable, h]

/-- Reinterpret literal row fields as a raw constraint without
changing the field encoding. -/
noncomputable def rowFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint
      (prodBitEncoding N_booleanCSPPlanarLabelEmbeddingProgram LN_booleanCSPPlanarLabelEmbeddingProgram) C_booleanCSPPlanarLabelEmbeddingProgram := by
  have hpoly : PolytimeComputable (prodBitEncoding N_booleanCSPPlanarLabelEmbeddingProgram LN_booleanCSPPlanarLabelEmbeddingProgram) C_booleanCSPPlanarLabelEmbeddingProgram
      RawConstraint.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity (prodBitEncoding N_booleanCSPPlanarLabelEmbeddingProgram LN_booleanCSPPlanarLabelEmbeddingProgram)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawConstraint.deserialise hpoly

@[simp] theorem rowFromFieldsProgram_run
    (fields : ℕ × List ℕ) :
    rowFromFieldsProgram.run fields =
      RawConstraint.deserialise fields := rfl

/-- Print a mapped constraint label and copy its ordered scope. -/
noncomputable def CSPFixedLabelEmbedding.mapConstraintProgram
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target) :
    Program RawConstraint RawConstraint C_booleanCSPPlanarLabelEmbeddingProgram C_booleanCSPPlanarLabelEmbeddingProgram :=
  rowFromFieldsProgram.comp
    ((embedding.numericLabelProgram.comp RawConstraint.labelProgram).fanout
      RawConstraint.scopeProgram)

/-- The constraint program maps a constraint. -/
@[simp] theorem CSPFixedLabelEmbedding.mapConstraintProgram_run
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (item : RawConstraint) :
    embedding.mapConstraintProgram.run item =
      embedding.mapConstraint item := by
  simp [CSPFixedLabelEmbedding.mapConstraintProgram,
    CSPFixedLabelEmbedding.mapConstraint,
    RawConstraint.deserialise]

/-- Reinterpret complete numeric CSP fields under the same raw
instance encoding. -/
noncomputable def codeFromFieldsProgram :
    Program (ℕ × List RawConstraint) RawInstance
      (prodBitEncoding unaryNatBitEncoding LC) Raw := by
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
  exact Program.ofPolytime _ _ RawInstance.deserialise hpoly

@[simp] theorem codeFromFieldsProgram_run
    (fields : ℕ × List RawConstraint) :
    codeFromFieldsProgram.run fields =
      RawInstance.deserialise fields := rfl

/-- One standard-TM2 pass maps the fixed numeric label on every
constraint row and preserves variable counts and ordered scopes. -/
noncomputable def CSPFixedLabelEmbedding.mapCodeProgram
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target) :
    Program RawInstance RawInstance Raw Raw :=
  codeFromFieldsProgram.comp
    (RawInstance.variableCountUnaryProgram.fanout
      ((mapFramedList embedding.mapConstraintProgram).comp
        RawInstance.constraintsFrameProgram))

/-- The code program maps a code. -/
@[simp] theorem CSPFixedLabelEmbedding.mapCodeProgram_run
    {K : Type} [Field K]
    {source target : WeightedLanguage K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (code : RawInstance) :
    embedding.mapCodeProgram.run code = embedding.mapCode code := by
  apply RawInstance.ext
  · simp [CSPFixedLabelEmbedding.mapCodeProgram,
      CSPFixedLabelEmbedding.mapCode,
      RawInstance.deserialise]
  · simp [CSPFixedLabelEmbedding.mapCodeProgram,
      CSPFixedLabelEmbedding.mapCode,
      RawInstance.deserialise]

/-- The complete source program changes only numeric CSP labels;
the physically encoded RawCode and all its rotations are copied. -/
noncomputable def CSPFixedLabelEmbedding.mapPlanarSourceProgram
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P source)
      (FixedLanguageRawPlanarIncidenceSource P target)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P source)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P target) := by
  let raw := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P source)
  let numeric := (projectFirst Raw rawCodeBitEncoding).comp raw
  let geometry := (projectSecond Raw rawCodeBitEncoding).comp raw
  let pair := (embedding.mapCodeProgram.comp numeric).fanout geometry
  exact pair.certifyOutput (by
    intro input
    change RawPlanarIncidenceValid P target
      (embedding.mapCodeProgram.run input.val.1, input.val.2)
    rw [embedding.mapCodeProgram_run]
    exact (embedding.mapPlanarSource P input).property)

/-- The planar source program maps the code and keeps the geometry. -/
@[simp] theorem CSPFixedLabelEmbedding.mapPlanarSourceProgram_run_val
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (input : FixedLanguageRawPlanarIncidenceSource P source) :
    ((embedding.mapPlanarSourceProgram P).run input).val =
      (embedding.mapCode input.val.1, input.val.2) := by
  simp [CSPFixedLabelEmbedding.mapPlanarSourceProgram]

/-- The label embedding program maps a planar source along the embedding. -/
@[simp] theorem CSPFixedLabelEmbedding.mapPlanarSourceProgram_run
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target)
    (input : FixedLanguageRawPlanarIncidenceSource P source) :
    (embedding.mapPlanarSourceProgram P).run input =
      embedding.mapPlanarSource P input := by
  apply Subtype.ext
  exact embedding.mapPlanarSourceProgram_run_val P input

/-- The query answer already equals the source value; select the
field answer and discard the original encoded source word. -/
noncomputable def CSPFixedLabelEmbedding.recoveryProgram
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (_embedding : CSPFixedLabelEmbedding source target) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P source × P.K) P.K
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P source)
        P.bitEncoding) P.bitEncoding :=
  projectSecond
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P source)
    P.bitEncoding

/-- Exact standard-TM2 one-query reduction along a fixed language
label embedding, including the full planar incidence certificate. -/
noncomputable def CSPFixedLabelEmbedding.structuredFiniteQuery
    (P : Presentation 2)
    {source target : WeightedLanguage P.K 2}
    (embedding : CSPFixedLabelEmbedding source target) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P source)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P target)
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P source)
      (fixedLanguageRawPlanarIncidenceCSPValue P target) :=
  ({ transformProgram := embedding.mapPlanarSourceProgram P
     recoverProgram := embedding.recoveryProgram P
     correct := fun input => by
       simp only [CSPFixedLabelEmbedding.recoveryProgram,
         projectSecond_run,
         embedding.mapPlanarSourceProgram_run]
       exact embedding.mapPlanarSource_value P input } :
    ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P source)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P target)
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P source)
      (fixedLanguageRawPlanarIncidenceCSPValue P target)).toStructuredFiniteQuery 0

end SymPlGH.Bridge
