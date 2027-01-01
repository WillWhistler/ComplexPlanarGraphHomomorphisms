module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedPresentationExtendQuery

/-!
# Costed planar CSP presentation cast for a fixed list of helper rows

The fourth-root mixed compiler uses several temporary helper labels.
Their presence in the ambient palette has no effect on a fixed CSP
language or its complete incidence code. This is a single identity-
byte standard-TM2 cast for the entire fixed helper list.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPFixedPresentationExtendListQuery.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPFixedPresentationExtendListQuery

/-- The full-incidence validity certificate depends only on the
selected fixed weighted CSP language, for any finite list of added
background palette rows. -/
theorem rawPlanarIncidenceValid_extendList_iff
    (P : Presentation 2)
    (sigs : List (Statement.Signature P.K 2))
    (language : WeightedLanguage P.K 2)
    (input : RawInstance × RawCode) :
    RawPlanarIncidenceValid P language input ↔
      RawPlanarIncidenceValid (P.extend [] sigs) language input := by
  constructor
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches,
      h.planar⟩
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches,
      h.planar⟩

/-- The complete input word is copied exactly while the ambient
presentation acquires a fixed list of additional right signatures. -/
noncomputable def fixedCSPPresentationExtendListForwardProgram
    (P : Presentation 2)
    (sigs : List (Statement.Signature P.K 2))
    (language : WeightedLanguage P.K 2) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P language)
      (FixedLanguageRawPlanarIncidenceSource (P.extend [] sigs) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] sigs) language) := by
  let raw := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P language)
  exact raw.certifyOutput (by
    intro input
    exact (rawPlanarIncidenceValid_extendList_iff
      P sigs language input.val).mp input.property)

/-- The forward program for a list extension keeps the underlying instance. -/
@[simp] theorem fixedCSPPresentationExtendListForwardProgram_run_val
    (P : Presentation 2)
    (sigs : List (Statement.Signature P.K 2))
    (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    ((fixedCSPPresentationExtendListForwardProgram
      P sigs language).run input).val = input.val := rfl

end SymPlGH.Bridge
