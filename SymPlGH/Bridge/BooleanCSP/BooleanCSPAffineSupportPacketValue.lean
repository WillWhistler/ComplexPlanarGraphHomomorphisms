module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPrintedPhaseSum
public import SymPlGH.Bridge.Boolean.BooleanFullPhaseAffinePacketValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPhasePacketProgram
public import Mathlib.Algebra.Module.Pi

/-!
# Exact value of the source-paid affine-support packet

On a checked numeric Boolean CSP source, successful support
elimination gives a physical free-coordinate phase packet. Its
constant phase and fixed-field Gaussian evaluation reproduce the
native weighted CSP partition value, including repeated variables
and nullary constraints. The program and value theorem have the
same fixed language, presentation and fourth-root resources.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open LinearMap (BilinForm)
open scoped Classical BigOperators

local instance (priority := high) affineSupportPacketAdd (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid
local instance (priority := high) affineSupportPacketModule (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)

/-- Successful source-paid packet compilation gives an exact
fixed-field value formula for the native weighted CSP. -/
theorem FixedLanguageAffineSupportPhaseTables.packetCompiler_success_value
    (hι : ι ^ 2 = -1)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis) :
    ∃ scalar : P.K,
      ∃ constantPhase : Fin 4,
        ∃ packet : BooleanFullPhaseBranchInput,
          (tables.packetCompilerProgram P language).run code =
            some (scalar, (constantPhase, packet)) ∧
          (code.denoteWeighted language hwell).partitionFunction =
            scalar *
              (fourthPhase ι (constantPhase.val : ZMod 4) *
                SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluator
                  P ι packet) := by
  let C : BilinForm (ZMod 2)
      (Fin code.variableCount → ZMod 2) :=
    ∑ c : Fin code.constraints.length,
      BooleanModFourQuadratic.pullbackPolar
        (tables.polar (code.labelAt hwell c))
        ((code.denoteWeighted language hwell).localBitLinearMap c)
  let Q : BooleanModFourQuadratic C :=
    tables.globalPhase P language code hwell
  let matrix : Fin code.variableCount →
      Fin code.variableCount → Bool :=
    fun i j => boolOfF2 (C (Pi.single i 1) (Pi.single j 1))
  let phases : Fin code.variableCount → Fin 4 :=
    fun i => phaseFin4 (Q (Pi.single i 1))
  let sourcePacket :=
    (tables.phaseOnlyTables P language).canonicalPacket
      P (tables.phaseOnlyLanguage P language) code
      (tables.phaseOnly_wellFormed P language code hwell)
  have hsourcePacket : sourcePacket.2 =
      (booleanMatrixOfFn matrix, List.ofFn phases) := by
    rfl
  have hsourceScalar : sourcePacket.1 =
      ∏ c : Fin code.constraints.length,
        tables.scalar (code.labelAt hwell c) := by
    rfl
  let affinePacket := booleanFullPhaseAffinePacket
    (sourcePacket.2, booleanCosetOfBasis basis)
  refine ⟨sourcePacket.1, affinePacket.1, affinePacket.2,
    ?_, ?_⟩
  · simpa [affinePacket, sourcePacket] using
      tables.packetCompilerProgram_checked P language code hwell
        basis hresult
  · have hmatrix : ∀ i j,
        boolToF2 (matrix i j) =
          C (Pi.single i 1) (Pi.single j 1) := by
      intro i j
      exact boolToF2_boolOfF2 _
    have hphases : ∀ i,
        ((phases i).val : ZMod 4) = Q (Pi.single i 1) := by
      intro i
      exact phaseFin4_cast _
    have hoffset := booleanCosetOfBasis_offset_length basis
    rw [tables.elimination_basis_length P language code hwell
      basis hresult] at hoffset
    have hgenerators : ∀ generator ∈ (booleanCosetOfBasis basis).2,
        generator.length = code.variableCount := by
      intro generator hgenerator
      rw [booleanCosetOfBasis_generator_width basis generator
        hgenerator]
      exact tables.elimination_basis_length P language code hwell
        basis hresult
    have hphysical := booleanFullPhaseAffinePacket_value
      P ι hι C Q matrix phases hmatrix hphases
      (booleanCosetOfBasis basis).1
      (booleanCosetOfBasis basis).2 hoffset hgenerators
    rw [← hsourcePacket] at hphysical
    have hraw := tables.raw_partitionFunction_free
      P language hι code hwell basis hresult
    rw [tables.freePhaseSum_field P language code hwell
      basis hresult] at hraw
    rw [← tables.printedPhaseSum_eq P language code hwell basis
      hresult] at hraw
    change (code.denoteWeighted language hwell).partitionFunction =
      (∏ c : Fin code.constraints.length,
        tables.scalar (code.labelAt hwell c)) *
        (∑ free : Fin (booleanCosetOfBasis basis).2.length → ZMod 2,
          fourthPhase ι
            (Q (booleanWordVector code.variableCount
                  (booleanCosetOfBasis basis).1 +
                booleanWordGeneratorLinearMap code.variableCount
                  (booleanCosetOfBasis basis).2 free))) at hraw
    calc
      (code.denoteWeighted language hwell).partitionFunction =
          sourcePacket.1 *
            (∑ free : Fin (booleanCosetOfBasis basis).2.length → ZMod 2,
              fourthPhase ι
                (Q (booleanWordVector code.variableCount
                      (booleanCosetOfBasis basis).1 +
                    booleanWordGeneratorLinearMap code.variableCount
                      (booleanCosetOfBasis basis).2 free))) := by
        rw [hsourceScalar]
        exact hraw
      _ = sourcePacket.1 *
          (fourthPhase ι (affinePacket.1.val : ZMod 4) *
            SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluator
              P ι affinePacket.2) := by
        rw [hsourcePacket] at hphysical
        exact congrArg (fun value : P.K => sourcePacket.1 * value)
          hphysical.symm

end SymPlGH.Bridge
