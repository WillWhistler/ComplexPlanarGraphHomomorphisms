module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryVertexParitySound
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
The face-mask program for the ordinary planar Gaussian evaluation: a standard costed face solve on
the raw bipartite map whose printed mask is the Koszul phase on every plane, and its version on the
official input.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev B_gaussianOrdinaryPlanarFaceMaskProgram := boolBitEncoding
abbrev LB_gaussianOrdinaryPlanarFaceMaskProgram := listBitEncoding B_gaussianOrdinaryPlanarFaceMaskProgram
abbrev OV_gaussianOrdinaryPlanarFaceMaskProgram := optionBitEncoding LB_gaussianOrdinaryPlanarFaceMaskProgram

variable {P : Presentation 2}

/-- One standard costed face solve on the raw bipartite map. -/
noncomputable def rawCodeOrdinaryPlanarFaceMaskProgram :
    Program RawCode (Option (List Bool))
      rawCodeBitEncoding OV_gaussianOrdinaryPlanarFaceMaskProgram :=
  solveNumericIncidenceParityProgram.comp
    (rawCodeFacePhaseTargetsProgram.fanout
      rawCodeFaceEndpointPairsProgram)

/-- The face mask program solves the incidence parity system given by the face phase targets and
    the face endpoint pairs of the code. -/
@[simp] theorem rawCodeOrdinaryPlanarFaceMaskProgram_run
    (code : RawCode) :
    rawCodeOrdinaryPlanarFaceMaskProgram.run code =
      solveNumericIncidenceParity
        (numericRawFacePhaseTargets code.toNumeric)
        (numericRawFaceEndpointPairs code.toNumeric) := by
  simp [rawCodeOrdinaryPlanarFaceMaskProgram]

/-- On every plane, the printed mask is exactly the Koszul phase on
even edge flows. The existential result is a property of the fixed
program output, not an uncosted choice of a mask. -/
theorem rawCodeOrdinaryPlanarFaceMask_some_phase
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane) :
    ∃ bits : List Bool,
      rawCodeOrdinaryPlanarFaceMaskProgram.run code =
        some bits ∧
      bits.length = code.edgeCount ∧
      ∀ flow ∈ evenEdgeFlows code,
        koszulBinaryPhase code flow =
          edgeMaskPhase
            (fun edge => boolFlipBit
              (bits[edge.val]?.getD false)) flow := by
  obtain ⟨rotation, hrotation, bits, hresult, hphase⟩ :=
    exists_rawDenseFaceSolver_phaseMask_of_isPlane
      code hleft hright hplane
  have hrun : rawCodeOrdinaryPlanarFaceMaskProgram.run code =
      some bits := by
    simpa [rawCodeOrdinaryPlanarFaceMaskProgram_run,
      rawDenseFaceMaskNumericData,
      rawCodeFacePhaseTargetsProgram_run,
      rawCodeFaceEndpointPairsProgram_run,
      solveNumericIncidenceParityProgram_run]
      using hresult
  have hlength : bits.length = code.edgeCount := by
    have hsolution :=
      solveNumericIncidenceParity_sound
        (numericRawFacePhaseTargets code.toNumeric)
        (numericRawFaceEndpointPairs code.toNumeric)
        bits (by simpa only
          [rawCodeOrdinaryPlanarFaceMaskProgram_run]
          using hrun)
    rw [hsolution.1]
    have hpairLength :=
      rawCodeFaceEndpointPairs_length code hleft
    rw [rawCodeFaceEndpointPairsProgram_run]
      at hpairLength
    exact hpairLength
  refine ⟨bits, hrun, hlength, ?_⟩
  intro flow hflow
  have hp := hphase flow hflow
  change koszulBinaryPhase code flow =
    edgeMaskPhase
      (fun edge => boolFlipBit
        (bits[edge.val]?.getD false)) flow
    at hp
  exact hp

/-- The official input uses the raw code's exact bytes for the
face-solver machine. -/
noncomputable def planeInputOrdinaryPlanarFaceMaskProgram
    (P : Presentation 2) :
    Program (PlaneInput P) (List Bool)
      (planeInputBitEncoding P) LB_gaussianOrdinaryPlanarFaceMaskProgram :=
  ((optionGetD LB_gaussianOrdinaryPlanarFaceMaskProgram []).comp
    rawCodeOrdinaryPlanarFaceMaskProgram).comp
      (Program.ofPolytime
        (planeInputBitEncoding P)
        rawCodeBitEncoding Subtype.val
        (ClosedOfficialEncoding.planeInput_rawCode_polytime P))

/-- The costed total program takes the successful branch on every
official planar input and prints exactly one mask bit per edge. -/
theorem planeInputOrdinaryPlanarFaceMask_run
    (P : Presentation 2) (input : PlaneInput P) :
    ∃ bits : List Bool,
      (planeInputOrdinaryPlanarFaceMaskProgram P).run input =
        bits ∧
      bits.length = input.val.edgeCount ∧
      ∀ flow ∈ evenEdgeFlows input.val,
        koszulBinaryPhase input.val flow =
          edgeMaskPhase
            (fun edge => boolFlipBit
              (bits[edge.val]?.getD false)) flow := by
  obtain ⟨bits, hrun, hlength, hphase⟩ :=
    rawCodeOrdinaryPlanarFaceMask_some_phase
      input.val input.property.1.2.2.1
        input.property.1.2.2.2 input.property.2
  refine ⟨bits, ?_, hlength, hphase⟩
  simp only [planeInputOrdinaryPlanarFaceMaskProgram,
    Program.comp_run, Program.ofPolytime_run,
    optionGetD_run, hrun, Option.getD_some]

end SymPlGH.Bridge.Gaussian
