module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedExtendedSourceCast

/-!
# Identity-byte planar CSP source transport across a palette extension

A fixed weighted CSP language determines the full-incidence source
predicate and its partition value. Extending the unrelated background
palette changes the `Presentation` index of the source type, so this
file supplies costed identity-byte transports in both directions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPFixedPresentationExtendQuery.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPFixedPresentationExtendQuery

/-- Change only the ambient presentation index to a fixed right
palette extension; the complete input pair is copied byte for byte. -/
noncomputable def fixedCSPPresentationExtendForwardProgram
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (language : WeightedLanguage P.K 2) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P language)
      (FixedLanguageRawPlanarIncidenceSource (P.extend [] [sig]) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] [sig]) language) := by
  let raw := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P language)
  exact raw.certifyOutput (by
    intro input
    exact (rawPlanarIncidenceValid_extend_iff P sig language input.val).mp
      input.property)

/-- The forward program for an extension keeps the underlying instance. -/
@[simp] theorem fixedCSPPresentationExtendForwardProgram_run_val
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    ((fixedCSPPresentationExtendForwardProgram P sig language).run input).val =
      input.val := rfl

/-- Change the ambient presentation index back to the original
palette, keeping the same fixed CSP language and physical bytes. -/
noncomputable def fixedCSPPresentationExtendBackwardProgram
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (language : WeightedLanguage P.K 2) :
    Program
      (FixedLanguageRawPlanarIncidenceSource (P.extend [] [sig]) language)
      (FixedLanguageRawPlanarIncidenceSource P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] [sig]) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language) := by
  let raw := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid (P.extend [] [sig]) language)
  exact raw.certifyOutput (by
    intro input
    exact (rawPlanarIncidenceValid_extend_iff P sig language input.val).mpr
      input.property)

/-- The backward program for an extension keeps the underlying instance. -/
@[simp] theorem fixedCSPPresentationExtendBackwardProgram_run_val
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource
      (P.extend [] [sig]) language) :
    ((fixedCSPPresentationExtendBackwardProgram P sig language).run input).val =
      input.val := rfl

end SymPlGH.Bridge
