module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguagePhysicalFiniteQuery
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalMapPlanarityProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Checker-accepted physical planar Boolean CSP source

For a fixed weighted language, the source word is a numeric CSP and a
physical cyclic occurrence row at each variable. The rotation and
Euler-planarity programs check those rows in standard TM2 time. The
well-formed-language predicate is still an erased domain condition.

The source word already contains the rotations. This module does not
construct them from a bare CSP code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The physical source with both numeric geometry checks accepted.
Only the CSP well-formedness proof is not produced by these checkers. -/
abbrev FixedLanguagePhysicalCheckedSource :=
  { input : PhysicalBooleanCSPBaseIncidence //
    ∃ _hwell : input.1.WellFormed language.toIndexedArityFamily,
      ∃ _haccepted : physicalRawRotationValidityProgram.run input = true,
        physicalRawMapPlanarityProgram.run input = true }

/-- The bit encoding of `FixedLanguagePhysicalCheckedSource P language`. -/
noncomputable def fixedLanguagePhysicalCheckedSourceBitEncoding :
    BitEncoding (FixedLanguagePhysicalCheckedSource P language) :=
  BitEncoding.restrict physicalBooleanCSPBaseIncidenceBitEncoding
    (fun input =>
      ∃ _hwell : input.1.WellFormed language.toIndexedArityFamily,
        ∃ _haccepted : physicalRawRotationValidityProgram.run input = true,
          physicalRawMapPlanarityProgram.run input = true)

/-- The numeric CSP of a checked physical source is well formed for the language. -/
theorem FixedLanguagePhysicalCheckedSource.wellFormed
    (input : FixedLanguagePhysicalCheckedSource P language) :
    input.val.1.WellFormed language.toIndexedArityFamily :=
  Classical.choose input.property

/-- The CSP value of a checked physical source. -/
noncomputable def fixedLanguagePhysicalCheckedCSPValue
    (input : FixedLanguagePhysicalCheckedSource P language) : P.K :=
  (input.val.1.denoteWeighted language
    (input.wellFormed P language)).partitionFunction

/-- After the two source-paid geometry tests accept, the physical word
has the same induced planar map used by the official-query compiler.
The adapter copies its exact encoded bytes. -/
noncomputable def fixedLanguagePhysicalCheckedToPlanarProgram :
    Program (FixedLanguagePhysicalCheckedSource P language)
      (FixedLanguagePhysicalPlanarSource P language)
      (fixedLanguagePhysicalCheckedSourceBitEncoding P language)
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language) := by
  let erase := Program.eraseSubtype
    physicalBooleanCSPBaseIncidenceBitEncoding
    (fun input =>
      ∃ _hwell : input.1.WellFormed language.toIndexedArityFamily,
        ∃ _haccepted : physicalRawRotationValidityProgram.run input = true,
          physicalRawMapPlanarityProgram.run input = true)
  exact erase.certifyOutput (by
    intro input
    rcases input.property with ⟨hwell, haccepted, hplanarCheck⟩
    exact ⟨hwell, haccepted,
      (physicalRawMapPlanarityProgram_iff_planar
        language input.val.1 hwell input.val.2 haccepted).mp hplanarCheck⟩)

/-- The checked-to-planar program keeps the underlying instance. -/
@[simp] theorem fixedLanguagePhysicalCheckedToPlanarProgram_run_val
    (input : FixedLanguagePhysicalCheckedSource P language) :
    ((fixedLanguagePhysicalCheckedToPlanarProgram P language).run input).val =
      input.val := by
  rfl

/-- The identity adapter preserves the exact weighted CSP partition
function, including zero-variable and nullary-constraint cases. -/
theorem fixedLanguagePhysicalCheckedToPlanarProgram_value
    (input : FixedLanguagePhysicalCheckedSource P language) :
    fixedLanguagePhysicalCSPValue P language
      ((fixedLanguagePhysicalCheckedToPlanarProgram P language).run input) =
    fixedLanguagePhysicalCheckedCSPValue P language input := by
  rfl

/-- An encoded planar-incidence CSP presentation can be used as a
hardness source only when it prints both the numeric CSP and every
variable rotation row in standard TM2 time. The two check certificates
are erased; their Boolean tests are the costed programs above. The
fixed constraint-port order is the numeric scope order. -/
structure FixedLanguagePlanarIncidencePrinter
    {Source : Type} (sourceEncoding : BitEncoding Source)
    (sourceValue : Source → P.K) where
  wordProgram : Program Source PhysicalBooleanCSPBaseIncidence
    sourceEncoding physicalBooleanCSPBaseIncidenceBitEncoding
  wellFormed : ∀ input,
    (wordProgram.run input).1.WellFormed
      language.toIndexedArityFamily
  rotationAccepted : ∀ input,
    physicalRawRotationValidityProgram.run
      (wordProgram.run input) = true
  planarAccepted : ∀ input,
    physicalRawMapPlanarityProgram.run
      (wordProgram.run input) = true
  value : ∀ input,
    ((wordProgram.run input).1.denoteWeighted language
      (wellFormed input)).partitionFunction = sourceValue input

/-- The printer as a program into checked physical sources. -/
noncomputable def FixedLanguagePlanarIncidencePrinter.toCheckedProgram
    {Source : Type} {sourceEncoding : BitEncoding Source}
    {sourceValue : Source → P.K}
    (printer : FixedLanguagePlanarIncidencePrinter
      P language sourceEncoding sourceValue) :
    Program Source (FixedLanguagePhysicalCheckedSource P language)
      sourceEncoding
      (fixedLanguagePhysicalCheckedSourceBitEncoding P language) :=
  printer.wordProgram.certifyOutput (by
    intro input
    exact ⟨printer.wellFormed input,
      printer.rotationAccepted input, printer.planarAccepted input⟩)

/-- The checked program of a printer keeps the CSP value. -/
theorem FixedLanguagePlanarIncidencePrinter.toCheckedProgram_value
    {Source : Type} {sourceEncoding : BitEncoding Source}
    {sourceValue : Source → P.K}
    (printer : FixedLanguagePlanarIncidencePrinter
      P language sourceEncoding sourceValue) (input : Source) :
    fixedLanguagePhysicalCheckedCSPValue P language
      ((printer.toCheckedProgram P language).run input) =
    sourceValue input := by
  exact printer.value input

/-- The printer as a parsimonious reduction into checked physical sources. -/
noncomputable def FixedLanguagePlanarIncidencePrinter.toCheckedParsimonious
    {Source : Type} {sourceEncoding : BitEncoding Source}
    {sourceValue : Source → P.K}
    (printer : FixedLanguagePlanarIncidencePrinter
      P language sourceEncoding sourceValue) :
    ProgramParsimonious sourceEncoding
      (fixedLanguagePhysicalCheckedSourceBitEncoding P language)
      sourceValue (fixedLanguagePhysicalCheckedCSPValue P language) where
  transformProgram := printer.toCheckedProgram P language
  correct := printer.toCheckedProgram_value P language

/-- The parsimonious reduction from checked physical sources to physical sources. -/
noncomputable def fixedLanguagePhysicalCheckedParsimonious :
    ProgramParsimonious
      (fixedLanguagePhysicalCheckedSourceBitEncoding P language)
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
      (fixedLanguagePhysicalCheckedCSPValue P language)
      (fixedLanguagePhysicalCSPValue P language) where
  transformProgram := fixedLanguagePhysicalCheckedToPlanarProgram P language
  correct := fixedLanguagePhysicalCheckedToPlanarProgram_value P language

end SymPlGH.Bridge
