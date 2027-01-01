module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram
public import SymPlGH.Bridge.PlaneFaceIncidenceSolver

/-!
# Meaning of the costed planar ordinary signing

Successful vertex-parity elimination supplies a base in an affine
coset of even edge flows. It does not assert that the base is a
nonzero term of the supplied matchgate charts. The costed face mask,
polar row, and dot product together give the literal public Koszul
phase on each chart-supported term in that coset.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

variable {P : Presentation 2}

/-- A complete Boolean dot product is the edge-mask pairing over
the binary field. -/
theorem ordinaryBoolDot_edgeMaskPhase
    (code : RawCode) (mask base : List Bool)
    (hmask : mask.length = code.edgeCount)
    (hbase : base.length = code.edgeCount) :
    boolFlipBit (boolDot mask base) =
      edgeMaskPhase
        (ordinaryListVector code mask)
        (ordinaryListVector code base) := by
  have hmaskList : mask = List.ofFn
      (fun edge : Fin code.edgeCount =>
        mask[edge.val]?.getD false) := by
    apply List.ext_getElem
    · simp [hmask]
    · intro index hfirst hsecond
      simp [List.getElem_ofFn,
        List.getElem?_eq_getElem hfirst]
  have hbaseList : base = List.ofFn
      (fun edge : Fin code.edgeCount =>
        base[edge.val]?.getD false) := by
    apply List.ext_getElem
    · simp [hbase]
    · intro index hfirst hsecond
      simp [List.getElem_ofFn,
        List.getElem?_eq_getElem hfirst]
  conv_lhs =>
    rw [hmaskList, hbaseList,
      SymPlGH.Bridge.boolFlipBit_boolDot_ofFn]
  rfl

/-- The printed edge-sign list is exactly the even-flow face mask
plus the polar coefficient row at the parity-solver base. -/
theorem planeInputOrdinaryAffineMask_some
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (baseBits : List Bool)
    (hbase :
      (rawCodeOrdinaryVertexParitySolverProgram tables).run
        input.val = some baseBits) :
    ordinaryListVector input.val
        ((planeInputOrdinaryAffineMaskProgram tables).run input) =
      ordinaryAffineMask input.val
        (ordinaryListVector input.val baseBits)
        (ordinaryListVector input.val
          ((planeInputOrdinaryPlanarFaceMaskProgram P).run input)) := by
  let code := input.val
  have hbaseLen : baseBits.length = code.edgeCount :=
    rawCodeOrdinaryVertexParitySolver_some_length tables code
      input.property.1.2.2.1 input.property.1.2.2.2
      baseBits hbase
  obtain ⟨faceBits, hface, hfaceLen, _⟩ :=
    planeInputOrdinaryPlanarFaceMask_run P input
  have hactualBase :
      (planeInputOrdinaryParityBaseProgram tables).run
        input = baseBits := by
    rw [planeInputOrdinaryParityBaseProgram_run, hbase]
    rfl
  rw [planeInputOrdinaryAffineMaskProgram_run,
    hactualBase, hface]
  funext edge
  have hfaceEdge : edge.val < faceBits.length := by
    simpa only [hfaceLen] using edge.isLt
  have hbaseEdge : edge.val < baseBits.length := by
    simpa only [hbaseLen] using edge.isLt
  have hpolarLength :
      (numericOrdinaryPolarRow code.toNumeric baseBits).length =
        code.edgeCount := by simp [hbaseLen]
  have hpolarEdge :
      edge.val < (numericOrdinaryPolarRow code.toNumeric baseBits).length := by
    simpa only [hpolarLength] using edge.isLt
  simp only [ordinaryListVector, ordinaryAffineMask,
    Pi.add_apply]
  change boolFlipBit
      ((boolRowXorPadded faceBits
        (numericOrdinaryPolarRow code.toNumeric baseBits))[edge.val]?.getD false) =
    boolFlipBit (faceBits[edge.val]?.getD false) +
      koszulPolarCoefficient code
        (ordinaryListVector code baseBits) edge
  rw [boolRowXorPadded,
    List.getElem?_eq_getElem (by simpa using hfaceEdge),
    List.getElem_mapIdx,
    List.getElem?_eq_getElem hpolarEdge]
  simp only [Option.getD_some]
  rw [SymPlGH.Bridge.boolFlipBit_xor]
  simpa only [List.getElem?_eq_getElem hfaceEdge,
    List.getElem?_eq_getElem hpolarEdge, Option.getD_some]
    using congrArg
      (fun x => boolFlipBit (faceBits[edge.val]?.getD false) + x)
      (numericOrdinaryPolarRow_rawCode code baseBits hbaseLen edge)

/-- The costed affine-phase bit is exactly `q(base) + mask(base)`.
This uses a parity solution, not a supported chart term. -/
theorem planeInputOrdinaryAffinePhase_some
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (baseBits : List Bool)
    (hbase :
      (rawCodeOrdinaryVertexParitySolverProgram tables).run
        input.val = some baseBits) :
    boolFlipBit
      ((planeInputOrdinaryAffinePhaseProgram tables).run input) =
      ordinaryAffinePhase input.val
        (ordinaryListVector input.val baseBits)
        (ordinaryListVector input.val
          ((planeInputOrdinaryPlanarFaceMaskProgram P).run input)) := by
  let code := input.val
  have hbaseLen : baseBits.length = code.edgeCount :=
    rawCodeOrdinaryVertexParitySolver_some_length tables code
      input.property.1.2.2.1 input.property.1.2.2.2
      baseBits hbase
  have hsignLen :=
    planeInputOrdinaryAffineMaskProgram_length tables input
  have hactualBase :
      (planeInputOrdinaryParityBaseProgram tables).run
        input = baseBits := by
    rw [planeInputOrdinaryParityBaseProgram_run, hbase]
    rfl
  rw [planeInputOrdinaryAffinePhaseProgram_run,
    hactualBase, SymPlGH.Bridge.boolFlipBit_xor]
  rw [numericOrdinaryKoszulPhase_rawCode code baseBits hbaseLen]
  rw [ordinaryBoolDot_edgeMaskPhase code
    ((planeInputOrdinaryAffineMaskProgram tables).run input)
    baseBits hsignLen hbaseLen]
  rw [planeInputOrdinaryAffineMask_some tables input baseBits hbase]
  rfl

end SymPlGH.Bridge.Gaussian
