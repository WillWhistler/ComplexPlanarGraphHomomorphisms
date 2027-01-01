module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedEQcResources
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource

/-!
# Encoded incidence transport for bounded even-parity palettes

Changing only the left Holant palette does not change a fixed-language
CSP incidence input: the numeric constraints, physically stored
rotation rows, numbered incidence code, and exact partition value
are identical. Both directions below are standard two-tape programs
that print the same source bytes with erased proof certificates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Bounded `EQᶜ` replacement leaves every field of the encoded
planar incidence validity certificate unchanged. -/
theorem caiFuBoundedEQcRawIncidenceValid_iff
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (maxArity : ℕ) (input : RawInstance × RawCode) :
    RawPlanarIncidenceValid P language input ↔
      RawPlanarIncidenceValid
        (caiFuBoundedEQcPresentation P maxArity) language input := by
  constructor
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches, h.planar⟩
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches, h.planar⟩

/-- The same complete encoded incidence code, certified against
the bounded `EQᶜ` presentation. -/
noncomputable def caiFuBoundedEQcIncidenceTransportProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (maxArity : ℕ) :
    Program (FixedLanguageRawPlanarIncidenceSource P language)
      (FixedLanguageRawPlanarIncidenceSource
        (caiFuBoundedEQcPresentation P maxArity) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuBoundedEQcPresentation P maxArity) language) := by
  let bits := prodBitEncoding RawInstance.complexityBitEncoding
    rawCodeBitEncoding
  let raw := Program.eraseSubtype bits
    (RawPlanarIncidenceValid P language)
  exact raw.certifyOutput (by
    intro input
    exact (caiFuBoundedEQcRawIncidenceValid_iff
      P language maxArity input.val).mp input.property)

/-- The bounded equality transport program keeps the underlying incidence instance. -/
@[simp] theorem caiFuBoundedEQcIncidenceTransportProgram_run_val
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (maxArity : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    ((caiFuBoundedEQcIncidenceTransportProgram
      P language maxArity).run input).val = input.val := rfl

/-- Transport back to the original presentation prints the same
encoded incidence bytes, without a planarity or validity oracle. -/
noncomputable def caiFuBoundedEQcIncidenceReturnProgram
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (maxArity : ℕ) :
    Program
      (FixedLanguageRawPlanarIncidenceSource
        (caiFuBoundedEQcPresentation P maxArity) language)
      (FixedLanguageRawPlanarIncidenceSource P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (caiFuBoundedEQcPresentation P maxArity) language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language) := by
  let bits := prodBitEncoding RawInstance.complexityBitEncoding
    rawCodeBitEncoding
  let raw := Program.eraseSubtype bits
    (RawPlanarIncidenceValid
      (caiFuBoundedEQcPresentation P maxArity) language)
  exact raw.certifyOutput (by
    intro input
    exact (caiFuBoundedEQcRawIncidenceValid_iff
      P language maxArity input.val).mpr input.property)

/-- The bounded equality return program keeps the underlying incidence instance. -/
@[simp] theorem caiFuBoundedEQcIncidenceReturnProgram_run_val
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (maxArity : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource
      (caiFuBoundedEQcPresentation P maxArity) language) :
    ((caiFuBoundedEQcIncidenceReturnProgram
      P language maxArity).run input).val = input.val := rfl

end SymPlGH.Bridge
