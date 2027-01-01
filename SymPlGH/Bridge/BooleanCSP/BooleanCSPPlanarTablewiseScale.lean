module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710SourceCast
public import SymPlGH.Problem.Nonplanar.NonplanarCSPTablewiseScaleProgram

/-!
# Per-label scaling on an encoded planar CSP source

Changing a fixed table by a nonzero label scalar preserves the complete
numeric incidence word and its planar rotation certificate. The public
constraint labels pay for the exact product of scalars in one standard
two-tape recovery program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPPlanarTablewiseScale.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPPlanarTablewiseScale

/-- Re-certify an unchanged complete planar incidence word after
scaling each fixed language table by its label scalar. -/
noncomputable def planarTablewiseScaleSource
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    FixedLanguageRawPlanarIncidenceSource P
      (language.scaleByLabel scale) := by
  let numeric := input.val.1
  let raw := input.val.2
  have hwell : numeric.WellFormed
      (language.scaleByLabel scale).toIndexedArityFamily :=
    input.property.wellFormed
  have hinc := input.incidence_counts P language
  have hzeroLeft : ∀ row ∈ raw.left, row.label = 0 := by
    change ∀ row ∈ input.val.2.left, row.label = 0
    rw [input.code_eq_embedding P language]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl
  have hzeroRight : ∀ row ∈ raw.right, row.label = 0 := by
    change ∀ row ∈ input.val.2.right, row.label = 0
    rw [input.code_eq_embedding P language]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl
  have hmajor : (sidePorts raw.right).map Fin.val =
      List.range raw.edgeCount := by
    have hh := input.source_right_port_word P language
    simpa [sidePorts, List.flatMap_def, List.map_flatten,
      List.map_map, Function.comp_def] using hh
  have harities : raw.right.map (fun row => row.ports.length) =
      numeric.constraints.map (fun item => item.scope.length) :=
    input.rightPortCounts_eq_scopeLengths P language
  have haccepted : physicalRawRotationValidityProgram.run
      (numeric, raw.left.map (fun row => row.ports.map Fin.val)) = true := by
    have h := input.property.rotationAccepted
    rw [rawIncidenceCSPPhysicalWordProgram_run] at h
    exact h
  exact ⟨input.val,
    rawPlanarIncidenceValid_of_rightMajor P
      (language.scaleByLabel scale)
      numeric hwell raw hinc.1 hinc.2
      hzeroLeft hzeroRight hmajor harities haccepted
      (input.code_is_plane P language)⟩

/-- Scaling the tables keeps the underlying source. -/
@[simp] theorem planarTablewiseScaleSource_val
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (planarTablewiseScaleSource P language scale input).val =
      input.val := rfl

/-- The standard-TM2 transport prints the same numeric CSP and the
same complete incidence code; only its erased certificate changes. -/
noncomputable def planarTablewiseScaleSourceProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P language)
      (FixedLanguageRawPlanarIncidenceSource P
        (language.scaleByLabel scale))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (language.scaleByLabel scale)) := by
  let raw := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P language)
  exact raw.certifyOutput (by
    intro input
    exact (planarTablewiseScaleSource P language scale input).property)

/-- The scaling program keeps the underlying source. -/
@[simp] theorem planarTablewiseScaleSourceProgram_run_val
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    ((planarTablewiseScaleSourceProgram P language scale).run input).val =
      input.val := rfl

/-- The partition value changes by precisely the product of its
public constraint-label scalars. -/
theorem planarTablewiseScaleSource_value
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    fixedLanguageRawPlanarIncidenceCSPValue P
      (language.scaleByLabel scale)
      (planarTablewiseScaleSource P language scale input) =
    (∏ row : Fin input.val.1.constraints.length,
      scale (input.val.1.labelAt input.property.wellFormed row)) *
      fixedLanguageRawPlanarIncidenceCSPValue P language input := by
  exact RawInstance.partitionFunction_scaleByLabel
    language scale input.val.1 input.property.wellFormed

/-- Read the product of the fixed scalars from the public numeric
constraint-label list of a certified planar source. -/
noncomputable def planarTablewiseScalarProductProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K) :
    Program (FixedLanguageRawPlanarIncidenceSource P language) P.K
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      P.bitEncoding := by
  let raw := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P language)
  let numeric := (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp raw
  exact (RawInstance.tablewiseScalarProductProgram
    P language scale).comp numeric

/-- The scalar product program multiplies the scales of all constraints. -/
@[simp] theorem planarTablewiseScalarProductProgram_run
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (planarTablewiseScalarProductProgram P language scale).run input =
      ∏ row : Fin input.val.1.constraints.length,
        scale (input.val.1.labelAt input.property.wellFormed row) := by
  exact RawInstance.tablewiseScalarProductProgram_run
    P language scale input.val.1 input.property.wellFormed

/-- Divide the scaled oracle answer by the source-paid product of
nonzero label scalars. -/
noncomputable def planarTablewiseUnscaleRecoveryProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P language × P.K)
      P.K
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
        P.bitEncoding) P.bitEncoding := by
  let inputEncoding := fixedLanguageRawPlanarIncidenceSourceBitEncoding
    P language
  let source := projectFirst inputEncoding P.bitEncoding
  let answer := projectSecond inputEncoding P.bitEncoding
  let product := (planarTablewiseScalarProductProgram
    P language scale).comp source
  exact P.divisionProgram.comp (answer.fanout product)

/-- The recovery program divides the answer by the product of the scales. -/
@[simp] theorem planarTablewiseUnscaleRecoveryProgram_run
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (answer : P.K) :
    (planarTablewiseUnscaleRecoveryProgram
      P language scale).run (input, answer) =
      answer /
        (∏ row : Fin input.val.1.constraints.length,
          scale (input.val.1.labelAt input.property.wellFormed row)) := by
  simp [planarTablewiseUnscaleRecoveryProgram]

/-- A one-query standard-TM2 reduction from an encoded planar CSP
language to its per-label scaled version. The geometry and encoded
query bytes are identical; the recovery program reads the exact
constraint-label product. -/
noncomputable def planarTablewiseScaleStructuredFiniteQuery
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (scale : Fin language.signatureCount → P.K)
    (hscale : ∀ label, scale label ≠ 0) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (language.scaleByLabel scale))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P language)
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (language.scaleByLabel scale)) :=
  ({ transformProgram :=
       planarTablewiseScaleSourceProgram P language scale
     recoverProgram :=
       planarTablewiseUnscaleRecoveryProgram P language scale
     correct := fun input => by
       rw [planarTablewiseUnscaleRecoveryProgram_run]
       change
         fixedLanguageRawPlanarIncidenceCSPValue P
           (language.scaleByLabel scale)
           (planarTablewiseScaleSource P language scale input) /
           (∏ row : Fin input.val.1.constraints.length,
             scale (input.val.1.labelAt input.property.wellFormed row)) =
         fixedLanguageRawPlanarIncidenceCSPValue P language input
       rw [planarTablewiseScaleSource_value]
       have hprod :
           (∏ row : Fin input.val.1.constraints.length,
             scale (input.val.1.labelAt input.property.wellFormed row))
               ≠ 0 := by
         apply Finset.prod_ne_zero_iff.mpr
         intro row _
         exact hscale _
       exact mul_div_cancel_left₀ _ hprod } :
    ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (language.scaleByLabel scale))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P language)
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (language.scaleByLabel scale))).toStructuredFiniteQuery 0

end SymPlGH.Bridge
