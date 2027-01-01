module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPlanarLift
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardCopyPhysicalOccurrence

/-!
# Identity-byte mixed CSP source cast for the physical host

The fixed-language CSP value and the complete incidence certificate
depend on the weighted right language, not on the unused background
palette entries of the presentation. The physical forward-copy host
uses `P.extend [] [g]`, whereas the mixed query uses `P` with the
same right language `F ∪ {g}`. This file transports the fully encoded
source between those two types with an identity standard-TM2 program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev CaiFuMixedRawPairBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

/-- The complete planar incidence predicate ignores the background
palette of its presentation once the weighted language is fixed. -/
theorem rawPlanarIncidenceValid_extend_iff
    (P : Presentation 2)
    (sig : Statement.Signature P.K 2)
    (language : WeightedLanguage P.K 2)
    (input : RawInstance × RawCode) :
    RawPlanarIncidenceValid P language input ↔
      RawPlanarIncidenceValid (P.extend [] [sig]) language input := by
  constructor
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches,
      h.planar⟩
  · intro h
    exact ⟨h.wellFormed, h.rotationAccepted, h.codeMatches,
      h.planar⟩

/-- One identity-byte standard-TM2 program views the public mixed
source as the extended-palette source expected by the physical
forward-copy host. -/
noncomputable def caiFuMixedExtendedSourceCastProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      (FixedLanguageRawPlanarIncidenceSource
        (P.extend [] [caiFuActualTernarySignature table])
        (languageOfList
          (P.extend [] [caiFuActualTernarySignature table]).palette.right))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding
        (P.extend [] [caiFuActualTernarySignature table])
        (languageOfList
          (P.extend [] [caiFuActualTernarySignature table]).palette.right)) := by
  let raw := (Program.identity CaiFuMixedRawPairBits).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (caiFuCor76MixedLanguage P table))
  exact raw.certifyOutput (by
    intro input
    exact (rawPlanarIncidenceValid_extend_iff P
      (caiFuActualTernarySignature table)
      (caiFuCor76MixedLanguage P table) input.val).mp
        input.property)

/-- The mixed source cast program returns the same underlying word. -/
@[simp] theorem caiFuMixedExtendedSourceCastProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    ((caiFuMixedExtendedSourceCastProgram P table).run input).val =
      input.val := rfl

/-- The checked physical forward-copy host can read the public mixed
source after the costed identity cast, with the same numeric and
incidence bytes. Its copy bound remains source dependent. -/
noncomputable def caiFuMixedForwardCopyExtendedPlaneInput
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    PlaneInput
      ((caiFuBoundedCopyPresentation P
        ((caiFuForwardIncidenceSource
          (P.extend [] [caiFuActualTernarySignature table])
          ((caiFuMixedExtendedSourceCastProgram P table).run
            input)).val.edgeCount + 2)).extend []
              [caiFuActualTernarySignature table]) :=
  caiFuForwardCopyExtendedSourcePlaneInput P
    (caiFuActualTernarySignature table)
    ((caiFuMixedExtendedSourceCastProgram P table).run input)

/-- Every physical right vertex of the mixed forward-copy host keeps
the original source constraint's zero-based label and row index. -/
theorem caiFuMixedForwardCopyExtendedPlaneInput_right_label
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (occ : Fin input.val.1.constraints.length) :
    ((caiFuMixedForwardCopyExtendedPlaneInput P table input).val.right[
      occ.val]?).map Row.label =
        some (input.val.1.constraintAt occ).label := by
  exact caiFuForwardCopyPlaneInputWithTernary_right_label
    (P.extend [] [caiFuActualTernarySignature table])
    ((caiFuMixedExtendedSourceCastProgram P table).run input) occ

/-- The mixed physical host has one right vertex per original
constraint record. -/
theorem caiFuMixedForwardCopyExtendedPlaneInput_right_length
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedForwardCopyExtendedPlaneInput P table input).val.right.length =
      input.val.1.constraints.length := by
  exact caiFuForwardCopyPlaneInputWithTernary_right_length
    (P.extend [] [caiFuActualTernarySignature table])
    ((caiFuMixedExtendedSourceCastProgram P table).run input)

end SymPlGH.Bridge
