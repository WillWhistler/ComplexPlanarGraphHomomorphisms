module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCanonicalMatchgateCharts
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyTernaryResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedEQcIncidenceTransport
public import SymPlGH.Bridge.Palette.PaletteLabelTableSemantics
public import SymPlGH.Statement.SignatureEncoding

/-!
# Canonical fixed-palette evaluator for the Cai–Fu `H₂M` easy side

For one fixed Boolean language, the physical palette contains only
the three fixed-copy compiler labels, its marker, and the language
symbols. The four background labels have explicit matchgate charts
after the common Hadamard change. Thus per-symbol charts suffice for
the exact standard-TM2 planar-incidence evaluator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Matrix

/-- The finite physical palette used for a language's matchgate
evaluation, with no unrelated background symbols. -/
def caiFuCanonicalH2MPalette
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2) : Palette P.K 2 where
  left := [caiFuCopySignature 1, caiFuCopySignature 3]
  right := [caiFuRightEqualitySignature,
    caiFuRightOneMarkerSignature] ++
    List.ofFn (fixedLanguageSymbolSignature P language)

/-- The language's selected right label follows the two fixed
connector and marker labels. -/
def caiFuCanonicalH2MConstraintLabel
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (label : Fin language.signatureCount) :
    Fin (caiFuCanonicalH2MPalette P language).right.length :=
  ⟨label.val + 2, by
    simp [caiFuCanonicalH2MPalette]⟩

/-- The canonical palette carries the symbol signature of each constraint label. -/
theorem caiFuCanonicalH2MConstraintLabel_get
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (label : Fin language.signatureCount) :
    (caiFuCanonicalH2MPalette P language).right.get
        (caiFuCanonicalH2MConstraintLabel P language label) =
      fixedLanguageSymbolSignature P language label := by
  simp [caiFuCanonicalH2MConstraintLabel,
    caiFuCanonicalH2MPalette,
    List.get_eq_getElem]

/-- Keep the same exact field and value encoding while using the
canonical fixed physical palette. -/
noncomputable def caiFuCanonicalH2MPresentation
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2) : Presentation 2 :=
  P.withPalette (caiFuCanonicalH2MPalette P language)

/-- A raw incidence instance is valid for the original presentation exactly when it is valid for
    the canonical one. -/
theorem caiFuCanonicalH2MRawIncidenceValid_iff
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (input : RawInstance × RawCode) :
    RawPlanarIncidenceValid P language input ↔
      RawPlanarIncidenceValid
        (caiFuCanonicalH2MPresentation P language) language input := by
  constructor
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches, h.planar⟩
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches, h.planar⟩

/-- Reuse the entire encoded incidence word with an erased validity
certificate for the canonical physical palette. -/
noncomputable def caiFuCanonicalH2MIncidenceTransportProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    Program (FixedLanguageRawPlanarIncidenceSource P language)
      (FixedLanguageRawPlanarIncidenceSource
        (caiFuCanonicalH2MPresentation P language) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuCanonicalH2MPresentation P language) language) := by
  let bits := prodBitEncoding RawInstance.complexityBitEncoding
    rawCodeBitEncoding
  let raw := Program.eraseSubtype bits
    (RawPlanarIncidenceValid P language)
  exact raw.certifyOutput (by
    intro input
    exact (caiFuCanonicalH2MRawIncidenceValid_iff
      P language input.val).mp input.property)

/-- The canonical transport program keeps the underlying incidence instance. -/
@[simp] theorem caiFuCanonicalH2MIncidenceTransportProgram_run_val
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    ((caiFuCanonicalH2MIncidenceTransportProgram
      P language).run input).val = input.val := rfl

theorem caiFuCopySignature_one_table
    {F : Type} [Field F]
    (states : Fin 1 → Fin 2) :
    (caiFuCopySignature (F := F) 1).table states = 1 := by
  have hstates : states = ![states 0] := by
    funext i
    fin_cases i
    rfl
  rw [hstates]
  generalize h : states 0 = state
  fin_cases state <;>
    simp [caiFuCopySignature, funext_iff, Fin.forall_fin_succ]

theorem caiFuSignatureTable_cast_of_eq
    {F : Type}
    (first second : Statement.Signature F 2)
    (h : first = second)
    (states : Fin second.arity → Fin 2) :
    first.table (fun i =>
      states (Fin.cast (congrArg Statement.Signature.arity h) i)) =
      second.table states := by
  cases h
  rfl

/-- The fixed-copy resource and right language rows are literal
labels in the canonical palette. -/
def caiFuCanonicalH2MRightResource
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2) :
    BooleanCSPFixedLanguageRightResource language
      (caiFuCanonicalH2MPalette P language) where
  copy := {
    unary := ⟨0, by simp [caiFuCanonicalH2MPalette]⟩
    ternary := ⟨1, by simp [caiFuCanonicalH2MPalette]⟩
    pair := ⟨0, by simp [caiFuCanonicalH2MPalette]⟩
    unaryArity := rfl
    ternaryArity := rfl
    pairArity := rfl
    unaryTable := by
      intro states
      exact caiFuCopySignature_one_table states
    ternaryTable := by
      intro states
      have hstates : states =
          ![states 0, states 1, states 2] := by
        funext i
        fin_cases i <;> rfl
      rw [hstates]
      exact caiFuCopySignature_three_table
        (states 0) (states 1) (states 2)
    pairTable := by
      intro states
      rfl }
  constraintLabel := caiFuCanonicalH2MConstraintLabel P language
  constraintArity := by
    intro label
    rw [caiFuCanonicalH2MConstraintLabel_get]
    rfl
  constraintTable := by
    intro label states
    have hsig := caiFuCanonicalH2MConstraintLabel_get
      P language label
    have htable := caiFuSignatureTable_cast_of_eq
      _ _ hsig states
    simpa [fixedLanguageSymbolSignature] using htable
  markerLabel := ⟨1, by simp [caiFuCanonicalH2MPalette]⟩
  markerArity := rfl
  markerTable := by
    intro states
    rfl

/-- Per-language matchgate charts determine every chart of the
canonical physical palette: all other physical labels are fixed
copy, equality, or marker resources. -/
noncomputable def caiFuCanonicalH2MPaletteCharts
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (symbolCharts : ∀ label : Fin language.signatureCount,
      OrdinaryBorderedMatchgateChart
        (SymPlGH.Problem.Holographic.presentation
          (caiFuCanonicalH2MPresentation P language)
          (caiFuHadamardMatrix (F := P.K)))
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))
          (fixedLanguageSymbolSignature P language label))) :
    OrdinaryBorderedMatchgatePalette
      (SymPlGH.Problem.Holographic.presentation
        (caiFuCanonicalH2MPresentation P language)
        (caiFuHadamardMatrix (F := P.K))) where
  left := by
    intro i
    change Fin 2 at i
    by_cases hzero : i.val = 0
    · have hi : i = 0 := Fin.ext hzero
      subst i
      change OrdinaryBorderedMatchgateChart
        (SymPlGH.Problem.Holographic.presentation
          (caiFuCanonicalH2MPresentation P language)
          (caiFuHadamardMatrix (F := P.K)))
        (SymPlGH.Problem.Holographic.leftSignature
          (caiFuHadamardMatrix (F := P.K))
          (caiFuCopySignature (F := P.K) 1))
      exact caiFuHadamardOneCopyChart
          (SymPlGH.Problem.Holographic.presentation
            (caiFuCanonicalH2MPresentation P language)
            (caiFuHadamardMatrix (F := P.K)))
    · have hone : i.val = 1 := by omega
      have hi : i = 1 := Fin.ext hone
      subst i
      change OrdinaryBorderedMatchgateChart
        (SymPlGH.Problem.Holographic.presentation
          (caiFuCanonicalH2MPresentation P language)
          (caiFuHadamardMatrix (F := P.K)))
        (SymPlGH.Problem.Holographic.leftSignature
          (caiFuHadamardMatrix (F := P.K))
          (caiFuCopySignature (F := P.K) 3))
      exact caiFuHadamardThreeCopyChart
          (SymPlGH.Problem.Holographic.presentation
            (caiFuCanonicalH2MPresentation P language)
            (caiFuHadamardMatrix (F := P.K)))
  right := by
    intro i
    have hlen :
        (SymPlGH.Problem.Holographic.presentation
          (caiFuCanonicalH2MPresentation P language)
          (caiFuHadamardMatrix (F := P.K))).palette.right.length =
          2 + language.signatureCount := by
      simp only [SymPlGH.Problem.Holographic.presentation,
        SymPlGH.Problem.Holographic.palette,
        caiFuCanonicalH2MPresentation, Presentation.withPalette,
        caiFuCanonicalH2MPalette, List.length_map,
        List.length_append, List.length_cons,
        List.length_nil, List.length_ofFn]
    by_cases hzero : i.val = 0
    · let j : Fin
          (SymPlGH.Problem.Holographic.presentation
            (caiFuCanonicalH2MPresentation P language)
            (caiFuHadamardMatrix (F := P.K))).palette.right.length :=
          ⟨0, by rw [hlen]; omega⟩
      have hi : i = j := Fin.ext hzero
      rw [hi]
      change OrdinaryBorderedMatchgateChart
        (SymPlGH.Problem.Holographic.presentation
          (caiFuCanonicalH2MPresentation P language)
          (caiFuHadamardMatrix (F := P.K)))
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))
          (caiFuRightEqualitySignature (F := P.K)))
      exact caiFuHadamardRightPairChart
        (SymPlGH.Problem.Holographic.presentation
          (caiFuCanonicalH2MPresentation P language)
          (caiFuHadamardMatrix (F := P.K)))
    · by_cases hone : i.val = 1
      · let j : Fin
            (SymPlGH.Problem.Holographic.presentation
              (caiFuCanonicalH2MPresentation P language)
              (caiFuHadamardMatrix (F := P.K))).palette.right.length :=
            ⟨1, by rw [hlen]; omega⟩
        have hi : i = j := Fin.ext hone
        rw [hi]
        change OrdinaryBorderedMatchgateChart
          (SymPlGH.Problem.Holographic.presentation
            (caiFuCanonicalH2MPresentation P language)
            (caiFuHadamardMatrix (F := P.K)))
          (SymPlGH.Problem.Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K))
            (caiFuRightOneMarkerSignature (F := P.K)))
        exact caiFuHadamardOneMarkerChart
          (SymPlGH.Problem.Holographic.presentation
            (caiFuCanonicalH2MPresentation P language)
            (caiFuHadamardMatrix (F := P.K)))
      · have hbound : i.val < 2 + language.signatureCount := by
          rw [← hlen]
          exact i.isLt
        let label : Fin language.signatureCount :=
          ⟨i.val - 2, by omega⟩
        have heq :
            fixedLanguageTransformedRightLabel
              (caiFuCanonicalH2MPresentation P language)
              language (caiFuCanonicalH2MRightResource P language)
              (caiFuHadamardMatrix (F := P.K)) label = i := by
          apply Fin.ext
          simp [fixedLanguageTransformedRightLabel,
            caiFuCanonicalH2MRightResource,
            caiFuCanonicalH2MConstraintLabel, label]
          omega
        rw [← heq]
        have hselected :=
          fixedLanguageTransformedRightLabel_get
            (caiFuCanonicalH2MPresentation P language)
            language (caiFuCanonicalH2MRightResource P language)
            (caiFuHadamardMatrix (F := P.K)) label
        have hsymbol := congrArg
          (SymPlGH.Problem.Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K)))
          (caiFuCanonicalH2MConstraintLabel_get P language label)
        exact (hselected.trans hsymbol).symm ▸ symbolCharts label

/-- The source-facing evaluator first retypes the identical encoded
incidence word, then runs the canonical palette's matchgate program. -/
noncomputable def caiFuCanonicalH2MSourceProgram
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (symbolCharts : ∀ label : Fin language.signatureCount,
      OrdinaryBorderedMatchgateChart
        (SymPlGH.Problem.Holographic.presentation
          (caiFuCanonicalH2MPresentation P language)
          (caiFuHadamardMatrix (F := P.K)))
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))
          (fixedLanguageSymbolSignature P language label))) :
    Program (FixedLanguageRawPlanarIncidenceSource P language) P.K
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P) := by
  let Q := caiFuCanonicalH2MPresentation P language
  exact (fixedLanguageRawIncidenceHolographicMatchgateProgram
    Q language (caiFuCanonicalH2MRightResource P language)
    (fun arity => Q.signatureTableBitEncoding arity)
    (caiFuHadamardMatrix (F := P.K))
    (caiFuHadamardMatrix_isUnit Q)
    (caiFuCanonicalH2MPaletteCharts P language symbolCharts)).comp
      (caiFuCanonicalH2MIncidenceTransportProgram P language)

/-- The canonical Holant-to-matchgate source program computes the planar incidence CSP value of
    each input. -/
theorem caiFuCanonicalH2MSourceProgram_exact
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (symbolCharts : ∀ label : Fin language.signatureCount,
      OrdinaryBorderedMatchgateChart
        (SymPlGH.Problem.Holographic.presentation
          (caiFuCanonicalH2MPresentation P language)
          (caiFuHadamardMatrix (F := P.K)))
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))
          (fixedLanguageSymbolSignature P language label)))
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (caiFuCanonicalH2MSourceProgram P language symbolCharts).run input =
      fixedLanguageRawPlanarIncidenceCSPValue P language input := by
  change (fixedLanguageRawIncidenceHolographicMatchgateProgram
    (caiFuCanonicalH2MPresentation P language) language
    (caiFuCanonicalH2MRightResource P language)
    (fun arity =>
      (caiFuCanonicalH2MPresentation P language).signatureTableBitEncoding
        arity)
    (caiFuHadamardMatrix (F := P.K))
    (caiFuHadamardMatrix_isUnit
      (caiFuCanonicalH2MPresentation P language))
    (caiFuCanonicalH2MPaletteCharts P language symbolCharts)).run
      ((caiFuCanonicalH2MIncidenceTransportProgram P language).run input) = _
  have hQ := fixedLanguageRawIncidenceHolographicMatchgateProgram_exact
    (caiFuCanonicalH2MPresentation P language) language
    (caiFuCanonicalH2MRightResource P language)
    (fun arity =>
      (caiFuCanonicalH2MPresentation P language).signatureTableBitEncoding
        arity)
    (caiFuHadamardMatrix (F := P.K))
    (caiFuHadamardMatrix_isUnit
      (caiFuCanonicalH2MPresentation P language))
    (caiFuCanonicalH2MPaletteCharts P language symbolCharts)
    ((caiFuCanonicalH2MIncidenceTransportProgram P language).run input)
  exact hQ.trans (by rfl)

/-- The H₂M semantic class has an exact standard-TM2 evaluator on
the original fully encoded fixed-language planar CSP source. -/
theorem caiFuCanonicalH2MSource_inFP
    (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (symbolCharts : ∀ label : Fin language.signatureCount,
      OrdinaryBorderedMatchgateChart
        (SymPlGH.Problem.Holographic.presentation
          (caiFuCanonicalH2MPresentation P language)
          (caiFuHadamardMatrix (F := P.K)))
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))
          (fixedLanguageSymbolSignature P language label))) :
    InFP
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) := by
  let program := caiFuCanonicalH2MSourceProgram
    P language symbolCharts
  have hfun :
      fixedLanguageRawPlanarIncidenceCSPValue P language =
        program.run := by
    funext input
    exact (caiFuCanonicalH2MSourceProgram_exact
      P language symbolCharts input).symm
  rw [hfun]
  exact program.polytime

end SymPlGH.Bridge
