module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPhasePacketProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportEliminationProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanCosetPrinter
public import SymPlGH.Complexity.Structured.BooleanFullPhaseAffinePacket
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid affine-support phase packet

The fixed language supplies the local support rows and quadratic
phase data. A single standard-TM2 program eliminates the support
rows, prints its Boolean affine coset, and pulls the physical phase
packet back to the free coordinates. The output is optional because
the support equations may be inconsistent. This module only prints
the exact packet; evaluating its Gaussian sum is a separate step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)

abbrev BooleanCSPAffineSupportPacketCompiler.CodeEncoding := RawInstance.complexityBitEncoding
open BooleanCSPAffineSupportPacketCompiler
abbrev BoolWordEncoding := listBitEncoding boolBitEncoding
abbrev BasisRowEncoding :=
  prodBitEncoding BoolWordEncoding boolBitEncoding
abbrev BasisEncoding :=
  listBitEncoding (optionBitEncoding BasisRowEncoding)
abbrev BooleanCSPAffineSupportPacketCompiler.PhaseEncoding := booleanFullPhaseBranchInputEncoding
private abbrev CosetEncoding :=
  prodBitEncoding BoolWordEncoding (listBitEncoding BoolWordEncoding)
abbrev BooleanCSPAffineSupportPacketCompiler.AffineEncoding :=
  prodBitEncoding phase4BitEncoding PhaseEncoding
noncomputable abbrev OutputEncoding_booleanCSPAffineSupportPacketCompiler (P : Presentation 2) :=
  prodBitEncoding P.bitEncoding AffineEncoding

/-- A complete physical packet on the free coordinates, or `none`
when the printed support equations have no solution. All variable
lengths are paid for by the numeric source code and intermediate
framed words. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.packetCompilerProgram :
    Program RawInstance
      (Option (P.K × (Fin 4 × BooleanFullPhaseBranchInput)))
      CodeEncoding (optionBitEncoding (OutputEncoding_booleanCSPAffineSupportPacketCompiler P)) := by
  let eliminated :=
    fixedAffineSupportEliminationProgram P language tables
  let present := (optionIsSomeProgram BasisEncoding).comp eliminated
  let basis := (optionGetD BasisEncoding []).comp eliminated
  let coset := booleanCosetOfBasisProgram.comp basis
  let phase := tables.phasePacketProgram P language
  let scalar :=
    (projectFirst P.bitEncoding PhaseEncoding).comp phase
  let globalPhase :=
    (projectSecond P.bitEncoding PhaseEncoding).comp phase
  let pulled := booleanFullPhaseAffinePacketProgram.comp
    (globalPhase.fanout coset)
  let packet := scalar.fanout pulled
  let selected := (optionSome (OutputEncoding_booleanCSPAffineSupportPacketCompiler P)).comp packet
  let absent := constant CodeEncoding
    (optionBitEncoding (OutputEncoding_booleanCSPAffineSupportPacketCompiler P)) none
  exact (selectByBool (optionBitEncoding (OutputEncoding_booleanCSPAffineSupportPacketCompiler P))).comp
    (present.fanout (selected.fanout absent))

/-- The packet compiler program runs support elimination and then assembles the phase packet. -/
@[simp] theorem FixedLanguageAffineSupportPhaseTables.packetCompilerProgram_run
    (code : RawInstance) :
    (tables.packetCompilerProgram P language).run code =
      ((fixedAffineSupportEliminationProgram
        P language tables).run code).map (fun basis =>
          (((tables.phasePacketProgram P language).run code).1,
          booleanFullPhaseAffinePacket
            (((tables.phasePacketProgram P language).run code).2,
              booleanCosetOfBasis basis))) := by
  simp only [FixedLanguageAffineSupportPhaseTables.packetCompilerProgram,
    Program.comp_run, Program.fanout_run, selectByBool_run,
    optionGetD_run, optionSome_run,
    constant_run, projectFirst_run, projectSecond_run,
    booleanCosetOfBasisProgram_run]
  cases h : (fixedAffineSupportEliminationProgram
    P language tables).run code with
  | none => simp [optionIsSomeProgram_run]
  | some basis =>
      simp only [optionIsSomeProgram_run, Option.isSome_some,
        ↓reduceIte, Option.getD_some, Option.map_some,
        Option.some.injEq, Prod.mk.injEq, true_and]
      simpa only [Prod.mk.eta] using
        booleanFullPhaseAffinePacketProgram_run
        ((tables.phasePacketProgram P language).run code).2
        (booleanCosetOfBasis basis).1
        (booleanCosetOfBasis basis).2

/-- On a checked source with a successful support eliminator, the
optional result is exactly the printed affine packet for that
basis. -/
theorem FixedLanguageAffineSupportPhaseTables.packetCompilerProgram_checked
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis) :
    (tables.packetCompilerProgram P language).run code =
      some (((tables.phaseOnlyTables P language).canonicalPacket
          P (tables.phaseOnlyLanguage P language) code
          (tables.phaseOnly_wellFormed P language code hwell)).1,
        booleanFullPhaseAffinePacket
          (((tables.phaseOnlyTables P language).canonicalPacket
            P (tables.phaseOnlyLanguage P language) code
            (tables.phaseOnly_wellFormed P language code hwell)).2,
            booleanCosetOfBasis basis)) := by
  rw [tables.packetCompilerProgram_run P language code, hresult]
  simp only [Option.map_some]
  rw [tables.phasePacketProgram_checked P language code hwell]

end SymPlGH.Bridge
