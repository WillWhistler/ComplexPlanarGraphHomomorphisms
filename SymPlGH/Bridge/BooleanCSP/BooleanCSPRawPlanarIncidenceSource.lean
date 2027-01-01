module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawIncidencePhysicalRowsPrinter
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguagePhysicalCheckedSource

/-!
# Encoded planar incidence source for a fixed Boolean CSP language

The encoded input consists of a numeric weighted CSP and a complete
numbered bipartite incidence `RawCode`. The code physically stores both
sides' cyclic port rows, including the variable rotations needed by the
fixed-palette compiler. Its erased certificate says that the code is
exactly the incidence code of the numeric source with its ordered
constraint ports, and that this rotation map is planar.

This source is suitable for a separately justified hardness statement
about encoded planar incidence CSPs. No map is produced from a bare CSP.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

abbrev BooleanCSPRawPlanarIncidenceSource.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPRawPlanarIncidenceSource

/-- The canonical numbered incidence code derived from a checked
numeric CSP and accepted physical variable rotations. Its right rows
are fixed by the ordered source scopes. -/
noncomputable def rawIncidenceExpectedCode
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, rows) = true) : RawCode :=
  (physicalRawVariableRotationNumbering language code hwell rows
    ((physicalRawRotationValidityProgram_eq_true_iff_valid
      language code hwell rows).mp haccepted)).rawCode
        (code.denoteWeighted language hwell)

/-- The full encoded incidence code must match the numeric CSP and its
extracted rotations. The map-plane field is a semantic certificate;
the Euler checker validates it from the same physical word. -/
structure RawPlanarIncidenceValid
    (input : RawInstance × RawCode) : Prop where
  wellFormed : input.1.WellFormed language.toIndexedArityFamily
  rotationAccepted : physicalRawRotationValidityProgram.run
    (rawIncidenceCSPPhysicalWordProgram.run input) = true
  codeMatches : input.2 = rawIncidenceExpectedCode P language input.1
    wellFormed (rawIncidenceCSPPhysicalWordProgram.run input).2
    rotationAccepted
  planar : (physicalRawAcceptedIncidenceMap language input.1
    wellFormed (rawIncidenceCSPPhysicalWordProgram.run input).2
    rotationAccepted).IsPlanar

/-- The source representation physically includes a complete numbered
incidence code, not merely an erased planar predicate on a bare CSP. -/
abbrev FixedLanguageRawPlanarIncidenceSource :=
  { input : RawInstance × RawCode //
    RawPlanarIncidenceValid P language input }

/-- The bit encoding of `FixedLanguageRawPlanarIncidenceSource P language`. -/
noncomputable def fixedLanguageRawPlanarIncidenceSourceBitEncoding :
    BitEncoding (FixedLanguageRawPlanarIncidenceSource P language) :=
  BitEncoding.restrict SourceBits
    (RawPlanarIncidenceValid P language)

/-- The CSP value of a raw planar incidence source. -/
noncomputable def fixedLanguageRawPlanarIncidenceCSPValue
    (input : FixedLanguageRawPlanarIncidenceSource P language) : P.K :=
  (input.val.1.denoteWeighted language
    input.property.wellFormed).partitionFunction

/-- The encoded incidence code is the base code of the semantic planar
embedding reconstructed from its checked physical variable rows. -/
theorem FixedLanguageRawPlanarIncidenceSource.code_eq_embedding
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    input.val.2 =
      ((physicalRawAcceptedPlanarIncidenceInput language input.val.1
        input.property.wellFormed
        (rawIncidenceCSPPhysicalWordProgram.run input.val).2
        input.property.rotationAccepted input.property.planar).numbering.rawCode
          (input.val.1.denoteWeighted language
            input.property.wellFormed)) := by
  exact input.property.codeMatches

/-- The source's physically encoded incidence map passes the costed
Euler-planarity test after the costed rotation validity test accepts. -/
theorem FixedLanguageRawPlanarIncidenceSource.planarity_check
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    physicalRawMapPlanarityProgram.run
      (rawIncidenceCSPPhysicalWordProgram.run input.val) = true := by
  have h := physicalRawMapPlanarityProgram_iff_planar
    language input.val.1 input.property.wellFormed
    (rawIncidenceCSPPhysicalWordProgram.run input.val).2
    input.property.rotationAccepted
  exact h.mpr input.property.planar

/-- A standard-TM2 program erases the validated full incidence map
and retains precisely the numeric CSP and physical variable rotations.
Its output proofs add no bytes. -/
noncomputable def fixedLanguageRawPlanarIncidenceToCheckedProgram :
    Program (FixedLanguageRawPlanarIncidenceSource P language)
      (FixedLanguagePhysicalCheckedSource P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguagePhysicalCheckedSourceBitEncoding P language) := by
  let raw := rawIncidenceCSPPhysicalWordProgram.restrictInput
    (predicate := RawPlanarIncidenceValid P language)
  exact raw.certifyOutput (by
    intro input
    exact ⟨input.property.wellFormed,
      input.property.rotationAccepted,
      FixedLanguageRawPlanarIncidenceSource.planarity_check
        P language input⟩)

/-- The checked program computes the physical checked code of a raw incidence source. -/
@[simp] theorem fixedLanguageRawPlanarIncidenceToCheckedProgram_run_val
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    ((fixedLanguageRawPlanarIncidenceToCheckedProgram
      P language).run input).val =
        rawIncidenceCSPPhysicalWordProgram.run input.val := by
  rfl

/-- The complete-incidence source and checked physical source denote
the same weighted CSP value. -/
theorem fixedLanguageRawPlanarIncidenceToCheckedProgram_value
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    fixedLanguagePhysicalCheckedCSPValue P language
      ((fixedLanguageRawPlanarIncidenceToCheckedProgram
        P language).run input) =
    fixedLanguageRawPlanarIncidenceCSPValue P language input := by
  rfl

/-- The full incidence-code source provides the concrete printer
resource required by generic physical-source hardness transport. -/
noncomputable def fixedLanguageRawPlanarIncidencePrinter :
    FixedLanguagePlanarIncidencePrinter P language
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) where
  wordProgram := rawIncidenceCSPPhysicalWordProgram.restrictInput
    (predicate := RawPlanarIncidenceValid P language)
  wellFormed input := input.property.wellFormed
  rotationAccepted input := input.property.rotationAccepted
  planarAccepted input :=
    FixedLanguageRawPlanarIncidenceSource.planarity_check P language input
  value input := by rfl

end SymPlGH.Bridge
