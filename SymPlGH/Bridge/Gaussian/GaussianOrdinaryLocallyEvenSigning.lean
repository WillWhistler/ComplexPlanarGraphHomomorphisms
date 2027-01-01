module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenParityBase
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCorrectedSigningProgram
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryWireSignCharacter

/-!
# Corrected signing on the entire locally even sector

The costed parity solver's base need not be a nonzero chart term.
Every locally even assignment lies in its affine even-flow coset,
so the same polar and planar face identities give the corrected
physical wire sign on zero-valued even chart entries as well.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian


open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian

variable {P : Presentation 2}

/-- For a locally even assignment the Koszul phase equals the affine signing phase. -/
theorem planeInputOrdinaryAffineSigning_locallyEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (baseBits : List Bool)
    (hbase :
      (rawCodeOrdinaryVertexParitySolverProgram tables).run
        input.val = some baseBits)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    koszulBinaryPhase input.val
        (ordinaryOccupationBits assignment) =
      boolFlipBit
        ((planeInputOrdinaryAffinePhaseProgram tables).run input) +
      edgeMaskPhase
        (ordinaryListVector input.val
          ((planeInputOrdinaryAffineMaskProgram tables).run input))
        (ordinaryOccupationBits assignment) := by
  let code := input.val
  have hbaseParity :=
    rawCodeOrdinaryVertexParitySolver_some_base
      tables code input.property.1 baseBits hbase
  obtain ⟨faceBits, hface, _, hfacePhase⟩ :=
    planeInputOrdinaryPlanarFaceMask_run P input
  have hmask : ∀ flow ∈ evenEdgeFlows code,
      koszulBinaryPhase code flow =
        edgeMaskPhase
          (ordinaryListVector code faceBits) flow := by
    intro flow hflow
    exact hfacePhase flow hflow
  have hcoset := ordinaryLocallyEven_add_parityBase_evenFlow
    tables input assignment heven
      (ordinaryListVector code baseBits) hbaseParity
  have hphase := ordinaryAffineMask_phase code
    (ordinaryListVector code baseBits)
    (ordinaryListVector code faceBits)
    (ordinaryOccupationBits assignment) hmask hcoset
  rw [← hface] at hphase
  rw [← planeInputOrdinaryAffineMask_some tables input baseBits hbase,
    ← planeInputOrdinaryAffinePhase_some tables input baseBits hbase]
    at hphase
  exact hphase

/-- For a locally even assignment the signed wire phase matches the Pfaffian phase. -/
theorem planeInputOrdinarySignedWirePhase_locallyEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (baseBits : List Bool)
    (hbase :
      (rawCodeOrdinaryVertexParitySolverProgram tables).run
        input.val = some baseBits)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (wireMask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask wireMask) :
    boolFlipBit
        ((planeInputOrdinaryPfaffianPhaseProgram tables).run input) +
      (∑ edge ∈ wireMask,
        ordinaryListVector input.val
          ((planeInputOrdinaryAffineMaskProgram tables).run input)
          edge) =
      koszulBinaryPhase input.val
        (ordinaryOccupationBits assignment) := by
  let signed := ordinaryListVector input.val
    ((planeInputOrdinaryAffineMaskProgram tables).run input)
  have hphase :=
    planeInputOrdinaryAffineSigning_locallyEven tables input
      baseBits hbase assignment heven
  have htotal :=
    planeInputOrdinaryPfaffianPhase_totalSign tables input
  have hsplit := ordinaryWireMask_phase_split signed wireMask
  rw [hoccupation] at hphase
  change _ + (∑ edge ∈ wireMask, signed edge) = _
  rw [htotal, hsplit]
  have hself :
      (∑ edge : Fin input.val.edgeCount, signed edge) +
        (∑ edge : Fin input.val.edgeCount, signed edge) = 0 :=
    CharTwo.add_self_eq_zero _
  calc
    boolFlipBit
        ((planeInputOrdinaryAffinePhaseProgram tables).run input) +
        (∑ edge : Fin input.val.edgeCount, signed edge) +
        ((∑ edge : Fin input.val.edgeCount, signed edge) +
          edgeMaskPhase signed
            (ordinaryOccupationOfWireMask wireMask)) =
      boolFlipBit
        ((planeInputOrdinaryAffinePhaseProgram tables).run input) +
          edgeMaskPhase signed
            (ordinaryOccupationOfWireMask wireMask) := by
      rw [add_assoc, ← add_assoc
        (∑ edge : Fin input.val.edgeCount, signed edge), hself]
      simp
    _ = _ := by simpa only [hoccupation] using hphase.symm

/-- The checked corrected phase and selected-wire bits equal the
public Koszul exponent plus the compiler's physical reversal and
fixed auxiliary pair crossing on every locally even term. -/
theorem planeInputOrdinaryCorrectedSign_locallyEven
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (baseBits : List Bool)
    (hbase :
      (rawCodeOrdinaryVertexParitySolverProgram tables).run
        input.val = some baseBits)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (wireMask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask wireMask) :
    boolFlipBit
        ((planeInputOrdinaryCorrectedPhaseProgram tables).run input) +
      (∑ edge ∈ wireMask,
        ordinaryListVector input.val
          ((planeInputOrdinaryCorrectedMaskProgram tables).run input)
          edge) =
      koszulBinaryPhase input.val
          (ordinaryOccupationBits assignment) +
        (∑ edge : Fin input.val.edgeCount,
          ordinaryOccupationBits assignment edge) +
        auxiliaryPairCrossPhase
          (ordinaryCompiledModeBlocks tables input.val
            assignment) := by
  have hold := planeInputOrdinarySignedWirePhase_locallyEven
    tables input baseBits hbase assignment heven
      wireMask hoccupation
  rw [planeInputOrdinaryCorrectedPhaseProgram_run,
    planeInputOrdinaryCorrectedMask_wireSum]
  rw [SymPlGH.Bridge.boolFlipBit_xor,
    SymPlGH.Bridge.boolFlipBit_xor,
    boolFlipBit_bodd,
    planeInputOrdinaryAuxiliaryPairPhaseProgram_correct]
  have hcount := ordinaryOccupationOfWireMask_sum wireMask
  rw [← hoccupation] at hcount
  rw [← hold, hcount]
  abel

end SymPlGH.Bridge.Gaussian
