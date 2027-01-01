module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityCertifiedSourceProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceCriterion
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceEndpoint
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRightArity
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceGeometry

/-!
# Removing the temporary EQ₂ label from the final paid source

The complete physical scan leaves the same numeric CSP and planar
incidence code, but its typed source initially uses the extended
language. Every remaining label is in the original fixed roster, so
the identical bytes carry an original-language certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private theorem rightAppend_get {K : Type}
    (old : List (SymPlGH.Statement.Signature K 2))
    (extra : SymPlGH.Statement.Signature K 2)
    (label : Fin old.length) :
    (old ++ [extra]).get
        ⟨label.val, by simp only [List.length_append, List.length_singleton]; omega⟩ =
      old.get label := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  exact List.getElem_append_left label.isLt

/-- Absence of the appended numeric label revalidates every surviving
ordered row over the original finite right language. -/
theorem rightEqualityFinal_originalWellFormed
    {K : Type} (old : List (SymPlGH.Statement.Signature K 2))
    (extra : SymPlGH.Statement.Signature K 2)
    (code : RawInstance)
    (hwell : code.WellFormed
      (languageOfList (old ++ [extra])).toIndexedArityFamily)
    (hcomplete : rightEqualityFirstRawIndex old.length code =
      code.constraints.length) :
    code.WellFormed (languageOfList old).toIndexedArityFamily := by
  have hnotMem : old.length ∉ code.constraints.map RawConstraint.label := by
    intro hmem
    have hlt := List.idxOf_lt_length_iff.mpr hmem
    have : rightEqualityFirstRawIndex old.length code <
        code.constraints.length := by
      simpa [rightEqualityFirstRawIndex] using hlt
    omega
  refine ⟨?_⟩
  intro row hrow
  have hsource := hwell.constraintWellFormed row hrow
  have hne : row.label ≠ old.length := by
    intro heq
    apply hnotMem
    exact List.mem_map.mpr ⟨row, hrow, heq⟩
  have hbound : row.label < old.length := by
    have := hsource.label_lt
    change row.label < (old ++ [extra]).length at this
    simp only [List.length_append, List.length_singleton] at this
    omega
  refine ⟨hbound, ?_, hsource.variables_lt⟩
  change row.scope.length = (old.get ⟨row.label, hbound⟩).arity
  have happ := rightAppend_get old extra ⟨row.label, hbound⟩
  have hsourceLength := hsource.scopeLength
  change row.scope.length =
    ((old ++ [extra]).get ⟨row.label, hsource.label_lt⟩).arity at hsourceLength
  have hs : (⟨row.label, hsource.label_lt⟩ : Fin (old ++ [extra]).length) =
      ⟨row.label, by simp only [List.length_append, List.length_singleton]; omega⟩ :=
    Fin.ext rfl
  rw [hs, happ] at hsourceLength
  exact hsourceLength

/-- Generic same-byte re-certification under a second fixed language
when the complete numeric word is already well formed there. -/
noncomputable def FixedLanguageRawPlanarIncidenceSource.recertify
    (P : Presentation 2)
    (source target : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P source)
    (hwell : input.val.1.WellFormed target.toIndexedArityFamily) :
    FixedLanguageRawPlanarIncidenceSource P target := by
  let numeric := input.val.1
  let raw := input.val.2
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
      numeric.constraints.map (fun item => item.scope.length) :=
    input.rightPortCounts_eq_scopeLengths P source
  have haccepted : physicalRawRotationValidityProgram.run
      (numeric, raw.left.map (fun row => row.ports.map Fin.val)) = true := by
    have h := input.property.rotationAccepted
    rw [rawIncidenceCSPPhysicalWordProgram_run] at h
    exact h
  exact ⟨input.val,
    rawPlanarIncidenceValid_of_rightMajor P target numeric hwell raw
      hinc.1 hinc.2 hzeroLeft hzeroRight hmajor harities haccepted
      (input.code_is_plane P source)⟩

/-- Recertifying a source keeps the underlying instance. -/
@[simp] theorem FixedLanguageRawPlanarIncidenceSource.recertify_val
    (P : Presentation 2)
    (source target : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P source)
    (hwell : input.val.1.WellFormed target.toIndexedArityFamily) :
    (input.recertify P source target hwell).val = input.val := rfl

/-- The final exact incidence source is typed over the original
right roster; no numeric or geometric bytes change. -/
noncomputable def rightEqualityFinalOriginalSource
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra])))
    (hcomplete : rightEqualityFirstRawIndex old.length input.val.1 =
      input.val.1.constraints.length) :
    FixedLanguageRawPlanarIncidenceSource P (languageOfList old) :=
  input.recertify P (languageOfList (old ++ [extra]))
    (languageOfList old)
    (rightEqualityFinal_originalWellFormed old extra input.val.1
      input.property.wellFormed hcomplete)

/-- Moving the final source back to the original roster keeps the underlying instance. -/
@[simp] theorem rightEqualityFinal_originalSource_val
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra])))
    (hcomplete : rightEqualityFirstRawIndex old.length input.val.1 =
      input.val.1.constraints.length) :
    (rightEqualityFinalOriginalSource P old extra input hcomplete).val =
      input.val := rfl

private theorem rightAppend_scopeTable_congr {K : Type}
    (first second : SymPlGH.Statement.Signature K 2)
    (same : first = second)
    (scope : List ℕ) {size : ℕ}
    (scopeBound : ∀ i ∈ scope, i < size)
    (firstLength : scope.length = first.arity)
    (secondLength : scope.length = second.arity)
    (assign : Fin size → Fin 2) :
    first.table (fun port => assign
        (Encoding.Table.boundedEntry scope firstLength scopeBound port)) =
      second.table (fun port => assign
        (Encoding.Table.boundedEntry scope secondLength scopeBound port)) := by
  cases same
  rfl

/-- Reinterpreting the final equality-free source over the original
roster preserves every local weight, including nullary and repeated
scopes, and hence the exact partition value. -/
theorem rightEqualityFinal_originalSource_value
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra])))
    (hcomplete : rightEqualityFirstRawIndex old.length input.val.1 =
      input.val.1.constraints.length) :
    fixedLanguageRawPlanarIncidenceCSPValue P (languageOfList old)
      (rightEqualityFinalOriginalSource P old extra input hcomplete) =
    fixedLanguageRawPlanarIncidenceCSPValue P
      (languageOfList (old ++ [extra])) input := by
  let output := rightEqualityFinalOriginalSource P old extra input hcomplete
  change (∑ a : Fin input.val.1.variableCount → Fin 2,
    (output.val.1.denoteWeighted (languageOfList old)
      output.property.wellFormed).assignmentWeight a) =
    ∑ a : Fin input.val.1.variableCount → Fin 2,
      (input.val.1.denoteWeighted (languageOfList (old ++ [extra]))
        input.property.wellFormed).assignmentWeight a
  apply Finset.sum_congr rfl
  intro assignment _
  refine (RawInstance.assignmentWeight_eq_rawProduct
      (languageOfList old) output.val.1
        output.property.wellFormed assignment).trans
    (Eq.trans ?_ (RawInstance.assignmentWeight_eq_rawProduct
      (languageOfList (old ++ [extra])) input.val.1
        input.property.wellFormed assignment).symm)
  apply congrArg List.prod
  apply List.map_congr_left
  intro row present
  have htarget := output.property.wellFormed.constraintWellFormed row present
  have hsource := input.property.wellFormed.constraintWellFormed row present
  refine (RawConstraint.weightAt_checked _ _ row htarget assignment).trans
    (Eq.trans ?_ (RawConstraint.weightAt_checked _ _ row hsource assignment).symm)
  exact (rightAppend_scopeTable_congr
    ((old ++ [extra]).get ⟨row.label, hsource.label_lt⟩)
    (old.get ⟨row.label, htarget.label_lt⟩)
    (rightAppend_get old extra ⟨row.label, htarget.label_lt⟩)
    row.scope hsource.variables_lt hsource.scopeLength
    htarget.scopeLength assignment).symm

/-- The full paid scan and the final language cast are one exact
program from the extended complete incidence source to the original
fixed roster and the counted free-variable correction. -/
noncomputable def rightEqualityPhysicalOriginalResult
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (hlabel : data.label.val = old.length)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList (old ++ [extra])))
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra]))) :
    FixedLanguageRawPlanarIncidenceSource P (languageOfList old) × ℕ := by
  let result := rightEqualityPhysicalCertifiedResult P
    (languageOfList (old ++ [extra])) data hplane input
  have hcomplete : rightEqualityFirstRawIndex old.length
      result.1.val.1 = result.1.val.1.constraints.length := by
    rw [← hlabel]
    exact rightEqualityPhysicalCertifiedSourceProgram_complete
      P (languageOfList (old ++ [extra])) data hplane input
  exact (rightEqualityFinalOriginalSource P old extra result.1 hcomplete,
    result.2)

/-- The original physical result has the same underlying instance as the certified physical result
    for the combined language. -/
@[simp] theorem rightEqualityPhysicalOriginalResult_val
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (hlabel : data.label.val = old.length)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList (old ++ [extra])))
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra]))) :
    (rightEqualityPhysicalOriginalResult P old extra data hlabel
      hplane input).1.val =
      (rightEqualityPhysicalCertifiedResult P
        (languageOfList (old ++ [extra])) data hplane input).1.val := rfl

set_option maxRecDepth 2048 in
/-- Exact output bytes of the counted physical scanner already encode
the original-language certified source; certificate changes erase. -/
theorem rightEqualityPhysicalOriginalResult_encode
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (hlabel : data.label.val = old.length)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList (old ++ [extra])))
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra]))) :
    rightEqualityPhysicalFoldStateBitEncoding.encode
      ((rightEqualityPhysicalSourceProgram P
        (languageOfList (old ++ [extra])) data).run input) =
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (languageOfList old)) natBitEncoding).encode
          (rightEqualityPhysicalOriginalResult P old extra data
            hlabel hplane input) := by
  rw [rightEqualityPhysicalCertifiedResult_encode P
    (languageOfList (old ++ [extra])) data hplane input]
  change
    (prodBitEncoding
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList (old ++ [extra]))) natBitEncoding).encode
      (rightEqualityPhysicalCertifiedResult P
        (languageOfList (old ++ [extra])) data hplane input) = _
  simp only [prodBitEncoding_encode]
  rfl

/-- Standard-TM2 paid removal of every occurrence of one appended
right EQ₂ relation, returning a source over the original fixed
language and the exact power-of-two correction exponent. -/
noncomputable def rightEqualityPhysicalOriginalSourceProgram
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (hlabel : data.label.val = old.length)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList (old ++ [extra]))) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList (old ++ [extra])))
      (FixedLanguageRawPlanarIncidenceSource P (languageOfList old) × ℕ)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList (old ++ [extra])))
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (languageOfList old)) natBitEncoding) := by
  let raw := rightEqualityPhysicalSourceProgram P
    (languageOfList (old ++ [extra])) data
  exact Program.ofPolytime _ _
    (rightEqualityPhysicalOriginalResult P old extra data hlabel hplane)
    (PolytimeComputable.transport_encoding
      (inputMap := id) (rawFunction := raw.run)
      (function := rightEqualityPhysicalOriginalResult P old extra
        data hlabel hplane)
      (fun _ => rfl)
      (rightEqualityPhysicalOriginalResult_encode P old extra
        data hlabel hplane)
      raw.polytime)

/-- The original source program computes the original physical result. -/
@[simp] theorem rightEqualityPhysicalOriginalSourceProgram_run
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (hlabel : data.label.val = old.length)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList (old ++ [extra])))
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra]))) :
    (rightEqualityPhysicalOriginalSourceProgram P old extra data
      hlabel hplane).run input =
      rightEqualityPhysicalOriginalResult P old extra data hlabel
        hplane input := rfl

/-- The original-language result is exactly the paid equality
elimination value before dividing by the recorded free-slot factor. -/
theorem rightEqualityPhysicalOriginalSourceProgram_value
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (hlabel : data.label.val = old.length)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList (old ++ [extra])))
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra]))) :
    let result := (rightEqualityPhysicalOriginalSourceProgram P old extra
      data hlabel hplane).run input
    fixedLanguageRawPlanarIncidenceCSPValue P (languageOfList old)
      result.1 =
      (2 : P.K) ^ result.2 *
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList (old ++ [extra])) input := by
  rw [rightEqualityPhysicalOriginalSourceProgram_run]
  let result := rightEqualityPhysicalCertifiedResult P
    (languageOfList (old ++ [extra])) data hplane input
  have hcomplete : rightEqualityFirstRawIndex old.length
      result.1.val.1 = result.1.val.1.constraints.length := by
    rw [← hlabel]
    exact rightEqualityPhysicalCertifiedSourceProgram_complete
      P (languageOfList (old ++ [extra])) data hplane input
  change fixedLanguageRawPlanarIncidenceCSPValue P (languageOfList old)
      (rightEqualityFinalOriginalSource P old extra result.1 hcomplete) =
    (2 : P.K) ^ result.2 *
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList (old ++ [extra])) input
  rw [rightEqualityFinal_originalSource_value P old extra result.1 hcomplete]
  exact rightEqualityPhysicalCertifiedSourceProgram_value P
    (languageOfList (old ++ [extra])) data hplane input

/-- The original-language result retains the paid correction bound. -/
theorem rightEqualityPhysicalOriginalSourceProgram_count_le
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (hlabel : data.label.val = old.length)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList (old ++ [extra])))
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra]))) :
    ((rightEqualityPhysicalOriginalSourceProgram P old extra data
      hlabel hplane).run input).2 ≤ input.val.1.constraints.length := by
  rw [rightEqualityPhysicalOriginalSourceProgram_run]
  exact rightEqualityPhysicalCertifiedSourceProgram_count_le P
    (languageOfList (old ++ [extra])) data hplane input

/-- The correction exponent is independently reprinted from the
original numeric source by the paid count scanner. This is the value
the recovery machine can recompute from its own input bytes. -/
theorem rightEqualityPhysicalOriginalSourceProgram_count_eq_sourceCount
    (P : Presentation 2)
    (old : List (SymPlGH.Statement.Signature P.K 2))
    (extra : SymPlGH.Statement.Signature P.K 2)
    (data : RightEqualityLiteralData
      (languageOfList (old ++ [extra])))
    (hlabel : data.label.val = old.length)
    (hplane : RightEqualityPlaneSurgery P
      (languageOfList (old ++ [extra])))
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList (old ++ [extra]))) :
    ((rightEqualityPhysicalOriginalSourceProgram P old extra data
      hlabel hplane).run input).2 =
      ((rightEqualitySourceCountProgram
        (languageOfList (old ++ [extra])) data).run input.val.1).2 := by
  rw [rightEqualityPhysicalOriginalSourceProgram_run]
  exact congrArg Prod.snd
    (rightEqualityPhysicalTrace_sourceComplete P
      (languageOfList (old ++ [extra])) data hplane input).1

end SymPlGH.Bridge
