module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageMatchgateClassBridge
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAdaptiveHardness
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceResponseBound
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFieldInvariantEasyClass
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFieldInvariantFullEncodedDichotomy
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Exact right roster for a fixed Boolean CSP language

Every fixed weighted language has a literal right-signature roster in
its given exact field. The presentation changes only its palette;
the complete encoded planar CSP source, value encoding and adaptive
hardness statements keep their original raw incidence bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The right-only exact presentation of an arbitrary fixed language.
No new coefficient field or signature table is introduced. -/
noncomputable def caiFuExactRightRosterPresentation
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    Presentation 2 :=
  P.withPalette
    { left := []
      right := List.ofFn (fixedLanguageSymbolSignature P language) }

private theorem weightedLanguage_eq_of_ordered_fields
    {K : Type} {d : ℕ} (first second : WeightedLanguage K d)
    (hcount : first.signatureCount = second.signatureCount)
    (harity : ∀ label : Fin first.signatureCount,
      first.arity label = second.arity (Fin.cast hcount label))
    (htable : ∀ label : Fin first.signatureCount,
      HEq (first.signature label)
        (second.signature (Fin.cast hcount label))) :
    first = second := by
  cases first with
  | mk firstIndexed firstTable =>
      cases second with
      | mk secondIndexed secondTable =>
          cases firstIndexed with
          | mk firstCount firstArity =>
              cases secondIndexed with
              | mk secondCount secondArity =>
                  cases hcount
                  have hArity : firstArity = secondArity := by
                    funext label
                    exact harity label
                  cases hArity
                  have hTable : firstTable = secondTable := by
                    funext label
                    exact eq_of_heq (htable label)
                  cases hTable
                  rfl

/-- The presentation's literal right list denotes exactly the
supplied fixed language, with dependent ordered tables equal. -/
theorem caiFuExactRightRoster_language_eq
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    languageOfList
      (caiFuExactRightRosterPresentation P language).palette.right =
        language := by
  let roster := List.ofFn (fixedLanguageSymbolSignature P language)
  have hcount : (languageOfList roster).signatureCount =
      language.signatureCount := List.length_ofFn
  apply weightedLanguage_eq_of_ordered_fields
    (languageOfList roster) language hcount
  · intro label
    simp [languageOfList, roster, fixedLanguageSymbolSignature]
    exact congrArg language.arity (Fin.ext rfl)
  · intro label
    change Fin (List.ofFn
      (fixedLanguageSymbolSignature P language)).length at label
    change (List.ofFn
      (fixedLanguageSymbolSignature P language)).length =
        language.signatureCount at hcount
    change ((List.ofFn (fixedLanguageSymbolSignature P language)).get
      label).table ≍ language.signature (Fin.cast hcount label)
    have hsig :
        (List.ofFn (fixedLanguageSymbolSignature P language)).get
          label =
        fixedLanguageSymbolSignature P language
          (Fin.cast hcount label) := by
      rw [List.get_ofFn]
    generalize hfirst :
      (List.ofFn (fixedLanguageSymbolSignature P language)).get
        label = first at hsig ⊢
    cases hsig
    exact HEq.rfl

/-- Re-certify the same numeric CSP and complete RawCode in the
original presentation. The field, language, ordered scopes and planar
rotation are unchanged by the right-only presentation. -/
noncomputable def caiFuExactRightRosterToOriginalSource
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource
      (caiFuExactRightRosterPresentation P language) language) :
    FixedLanguageRawPlanarIncidenceSource P language := by
  refine ⟨input.val, ?_⟩
  rcases input.property with ⟨hwell, haccepted, hcode, hplane⟩
  refine ⟨hwell, haccepted, ?_, hplane⟩
  exact hcode

/-- Moving an exact right roster source to the original source keeps the underlying instance. -/
@[simp] theorem caiFuExactRightRoster_toOriginalSource_val
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource
      (caiFuExactRightRosterPresentation P language) language) :
    (caiFuExactRightRosterToOriginalSource P language input).val =
      input.val := rfl

/-- The certified source cast prints the identical numeric CSP and
complete RawCode pair. Its standard machine is the identity on that
pair after the official subtype decoder has parsed the input. -/
noncomputable def caiFuExactRightRosterToOriginalSourceProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    Program
      (FixedLanguageRawPlanarIncidenceSource
        (caiFuExactRightRosterPresentation P language) language)
      (FixedLanguageRawPlanarIncidenceSource P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuExactRightRosterPresentation P language) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language) := by
  let rawEncoding :=
    prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
  let inputEncoding := fixedLanguageRawPlanarIncidenceSourceBitEncoding
    (caiFuExactRightRosterPresentation P language) language
  let outputEncoding := fixedLanguageRawPlanarIncidenceSourceBitEncoding
    P language
  let output := caiFuExactRightRosterToOriginalSource P language
  have hpoly : PolytimeComputable inputEncoding outputEncoding output := by
    apply PolytimeComputable.transport_encoding
      (rawInputEncoding := rawEncoding)
      (rawOutputEncoding := rawEncoding)
      (inputMap := Subtype.val)
      (rawFunction := id)
      (function := output)
    · intro input; rfl
    · intro input; rfl
    · exact (Program.identity rawEncoding).polytime
  exact Program.ofPolytime inputEncoding outputEncoding output hpoly

/-- The transport program computes the original source. -/
@[simp] theorem caiFuExactRightRoster_toOriginalSourceProgram_run
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource
      (caiFuExactRightRosterPresentation P language) language) :
    (caiFuExactRightRosterToOriginalSourceProgram P language).run
        input =
      caiFuExactRightRosterToOriginalSource P language input := rfl

/-- The original-field CSP partition value is unchanged by the
certificate cast. The same numeric weighted instance is evaluated. -/
theorem caiFuExactRightRoster_toOriginalSource_value
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource
      (caiFuExactRightRosterPresentation P language) language) :
    fixedLanguageRawPlanarIncidenceCSPValue P language
        (caiFuExactRightRosterToOriginalSource P language input) =
      fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuExactRightRosterPresentation P language)
        language input := by
  rfl

/-- One paid, parsimonious source conversion to the original exact
field presentation. The query count is one and no incidence byte or
output coordinate is altered. -/
noncomputable def caiFuExactRightRosterToOriginalFiniteQuery
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuExactRightRosterPresentation P language) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuExactRightRosterPresentation P language) language)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) := by
  let recode : ProgramParsimonious
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuExactRightRosterPresentation P language) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceCSPValue
        (caiFuExactRightRosterPresentation P language) language)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) :=
    { transformProgram :=
        caiFuExactRightRosterToOriginalSourceProgram P language
      correct := by
        intro input
        exact caiFuExactRightRoster_toOriginalSource_value
          P language input }
  exact (ProgramRecovery.ofParsimonious
    (valueBitEncoding P) recode).toStructuredFiniteQuery 0

/-- A palette-only change retains the original exact-field answer
codec, including its coordinate representation and bit width. -/
theorem caiFuExactRightRoster_valueEncoding_eq
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    valueBitEncoding (caiFuExactRightRosterPresentation P language) =
      valueBitEncoding P := rfl

/-- Any adaptive source hardness proved in the literal right-roster
presentation transfers back to the original presentation. The
composite uses the checked one-query identity-on-incidence TM2 and
the polynomial exact-field response bound. -/
theorem caiFuExactRightRoster_hard_to_original
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (hard : FixedLanguageRawPlanarIncidenceCSPTuringHard
      (caiFuExactRightRosterPresentation P language) language) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P language := by
  intro problem
  obtain ⟨outer⟩ := hard problem
  let inner := caiFuExactRightRosterToOriginalFiniteQuery
    P language
  rw [caiFuExactRightRoster_valueEncoding_eq P language] at outer
  exact ⟨outer.compOfOracleOutputSize inner []
    (fixedLanguageRawPlanarIncidence_valueBitEncoding_polynomialOutputSize
      P language)⟩

/-- The paper's literal complex A/P/H₂M predicate is likewise
invariant under the exact right-roster presentation. The complex
affine witness retains its support, scalar and phase terms verbatim. -/
theorem caiFuExactRightRoster_literalComplexEasyClass_iff
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    FixedLanguageCaiFuLiteralComplexCheckedEasyClass
        (caiFuExactRightRosterPresentation P language) language ↔
      FixedLanguageCaiFuLiteralComplexCheckedEasyClass
        P language := by
  have hproduct :
      FixedLanguageProductType
        (caiFuExactRightRosterPresentation P language) language ↔
      FixedLanguageProductType P language := by rfl
  have hcomplex :
      Nonempty (FixedLanguageCaiFuComplexAffineData
        (caiFuExactRightRosterPresentation P language) language) ↔
      Nonempty (FixedLanguageCaiFuComplexAffineData
        P language) := by
    constructor
    · rintro ⟨data⟩
      refine ⟨{
        supportRows := data.supportRows
        supportWidth := data.supportWidth
        scalar := data.scalar
        phaseTerms := data.phaseTerms
        exact := ?_ }⟩
      intro label assignment
      exact data.exact label assignment
    · rintro ⟨data⟩
      refine ⟨{
        supportRows := data.supportRows
        supportWidth := data.supportWidth
        scalar := data.scalar
        phaseTerms := data.phaseTerms
        exact := ?_ }⟩
      intro label assignment
      exact data.exact label assignment
  have hchart :
      FixedLanguageCaiFuH2MChartClass
        (caiFuExactRightRosterPresentation P language) language ↔
      FixedLanguageCaiFuH2MChartClass P language := by rfl
  simp only [FixedLanguageCaiFuLiteralComplexCheckedEasyClass,
    hproduct, hcomplex, hchart]

end SymPlGH.Bridge
