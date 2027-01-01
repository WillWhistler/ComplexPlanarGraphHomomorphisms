module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPulledBackValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhasePacketCorrect

/-!
# Source-paid phase packet for an affine-support language

The full-support packet printer only uses a fixed list of
local scalars, polar forms and phases to construct its output. A
synthetic language with exactly those phases as its complete tables
lets that printer be reused for an affine-support language. Its
source code has the same labels, arities and scopes. The synthetic
signature is used solely to certify the phase packet; support is
still governed by the original language's parity rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The full-support quadratic phase attached to each label, with
the same physical label and arity table as the original language. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.phaseOnlyLanguage
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι) :
    WeightedLanguage P.K 2 where
  toIndexedArityFamily := language.toIndexedArityFamily
  signature label assignment :=
    tables.scalar label * fourthPhase ι
      (tables.phase label
        (fun port => if assignment port = 1 then 1 else 0))

/-- Full-support tables for the synthetic phase-only language. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.phaseOnlyTables
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι) :
    FixedLanguageAffinePhaseTables P
      (tables.phaseOnlyLanguage P language) ι where
  scalar := tables.scalar
  polar := tables.polar
  phase := tables.phase
  exact := by
    intro label assignment
    rfl

/-- The synthetic phase-only language accepts exactly the same
checked numeric source codes. -/
theorem FixedLanguageAffineSupportPhaseTables.phaseOnly_wellFormed
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    code.WellFormed
      (tables.phaseOnlyLanguage P language).toIndexedArityFamily := by
  simpa [FixedLanguageAffineSupportPhaseTables.phaseOnlyLanguage]
    using hwell

/-- A single standard-TM2 program prints the complete global phase
packet from the numeric source word. The support equations do not
enter this packet. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.phasePacketProgram
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι) :
    Program RawInstance (P.K × BooleanFullPhaseBranchInput)
      RawInstance.complexityBitEncoding
      (prodBitEncoding P.bitEncoding
        booleanFullPhaseBranchInputEncoding) :=
  fixedAffinePhasePacketProgram P
    (tables.phaseOnlyLanguage P language)
    (tables.phaseOnlyTables P language)

/-- On checked numeric sources, the physical phase packet is the
canonical packet of the synthetic full-support phase language. -/
theorem FixedLanguageAffineSupportPhaseTables.phasePacketProgram_checked
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (tables.phasePacketProgram P language).run code =
      (tables.phaseOnlyTables P language).canonicalPacket P
        (tables.phaseOnlyLanguage P language) code
        (tables.phaseOnly_wellFormed P language code hwell) := by
  exact fixedAffinePhasePacketProgram_checked P
    (tables.phaseOnlyLanguage P language)
    (tables.phaseOnlyTables P language) code
    (tables.phaseOnly_wellFormed P language code hwell)

end SymPlGH.Bridge
