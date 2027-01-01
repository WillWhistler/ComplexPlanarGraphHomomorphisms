module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPacketValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportFreeSolutionProgram
public import SymPlGH.Bridge.Boolean.BooleanFullPhaseFixedFieldEvaluator
public import SymPlGH.Complexity.Structured.Finite

/-!
# Total fixed-field evaluator for a fixed affine-support language

The source-paid packet compiler returns `none` when the printed
support equations are inconsistent. The total evaluator defaults
that case to a zero scalar. A fixed finite lookup converts the
packet's constant fourth-root tag to the presented field, and the
Gaussian machine evaluates its free-coordinate table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)

abbrev BooleanCSPAffineSupportEvaluatorProgram.CodeEncoding := RawInstance.complexityBitEncoding
open BooleanCSPAffineSupportEvaluatorProgram
abbrev BooleanCSPAffineSupportEvaluatorProgram.PhaseEncoding := booleanFullPhaseBranchInputEncoding
abbrev BooleanCSPAffineSupportEvaluatorProgram.AffineEncoding :=
  prodBitEncoding phase4BitEncoding PhaseEncoding
noncomputable abbrev OutputEncoding_booleanCSPAffineSupportEvaluatorProgram (P : Presentation 2) :=
  prodBitEncoding P.bitEncoding AffineEncoding

/-- A fixed finite lookup for the constant fourth-root phase. -/
noncomputable def fixedAffineSupportFourthPhaseProgram :
    Program (Fin 4) P.K phase4BitEncoding P.bitEncoding :=
  ofFiniteDomain phase4BitEncoding P.bitEncoding
    (fun tag => fourthPhase ι (tag.val : ZMod 4))

/-- The fourth-phase program returns the fourth root of unity of a tag. -/
@[simp] theorem fixedAffineSupportFourthPhaseProgram_run
    (tag : Fin 4) :
    (fixedAffineSupportFourthPhaseProgram P (ι := ι)).run tag =
      fourthPhase ι (tag.val : ZMod 4) := rfl

/-- One standard-TM2 program from a numeric CSP source to an exact
coordinate-encoded value. It is total on malformed words too; exact
value semantics are stated for checked sources. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.evaluatorProgram :
    Program RawInstance P.K CodeEncoding P.bitEncoding := by
  let packet := tables.packetCompilerProgram P language
  let selected :=
    (optionGetD (OutputEncoding_booleanCSPAffineSupportEvaluatorProgram P)
      (0, (0, ([], [])))).comp packet
  let scalar := (projectFirst P.bitEncoding AffineEncoding).comp
    selected
  let affine := (projectSecond P.bitEncoding AffineEncoding).comp
    selected
  let tag := (projectFirst phase4BitEncoding PhaseEncoding).comp
    affine
  let phase := (fixedAffineSupportFourthPhaseProgram P (ι := ι)).comp
    tag
  let table := (projectSecond phase4BitEncoding PhaseEncoding).comp
    affine
  let gaussian :=
    (SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluatorProgram
      P ι).comp table
  let phaseValue := P.multiplicationProgram.comp
    (phase.fanout gaussian)
  exact P.multiplicationProgram.comp
    (scalar.fanout phaseValue)

/-- The affine support evaluator program computes the value from the selected support and phase
    data. -/
@[simp] theorem FixedLanguageAffineSupportPhaseTables.evaluatorProgram_run
    (code : RawInstance) :
    (tables.evaluatorProgram P language).run code =
      let selected :=
        ((tables.packetCompilerProgram P language).run code).getD
          (0, (0, ([], [])))
      selected.1 *
        (fourthPhase ι (selected.2.1.val : ZMod 4) *
          SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluator
            P ι selected.2.2) := by
  simp [FixedLanguageAffineSupportPhaseTables.evaluatorProgram,
    P.multiplicationProgram_run]

end SymPlGH.Bridge
