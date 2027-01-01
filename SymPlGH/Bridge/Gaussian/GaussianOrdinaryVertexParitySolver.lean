module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryVertexParityEndpoints
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySolverMachine
public import SymPlGH.Complexity.Structured.Option

/-!
# Costed affine base occupation for ordinary matchgate charts

The chart auxiliary parity at each vertex and the two row endpoints
of each physical edge form a finite incidence system over `ZMod 2`.
The standard TM2 Gaussian elimination solver prints one
Boolean occupation per edge, or `none` when the parity requirements
are inconsistent. This file keeps the solver outcome explicit: chart
support and the final Pfaffian sign require separate proofs.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev B_gaussianOrdinaryVertexParitySolver := boolBitEncoding
abbrev LB_gaussianOrdinaryVertexParitySolver := listBitEncoding B_gaussianOrdinaryVertexParitySolver
abbrev OV_gaussianOrdinaryVertexParitySolver := optionBitEncoding LB_gaussianOrdinaryVertexParitySolver

variable {P : Presentation 2}

/-- Standard TM2 elimination for the entire proof-free code. -/
noncomputable def numericOrdinaryVertexParitySolverProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program NumericCode (Option (List Bool))
      numericCodeBitEncoding OV_gaussianOrdinaryVertexParitySolver :=
  solveNumericIncidenceParityProgram.comp
    ((numericOrdinaryVertexTargetsProgram tables).fanout
      numericOrdinaryVertexEndpointPairsProgram)

/-- The vertex parity solver solves the incidence parity system given by the vertex targets and the
    endpoint pairs of the code. -/
@[simp] theorem numericOrdinaryVertexParitySolverProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : NumericCode) :
    (numericOrdinaryVertexParitySolverProgram tables).run code =
      solveNumericIncidenceParity
        (numericOrdinaryVertexTargets tables code)
        (numericOrdinaryVertexEndpointPairs code) := by
  simp [numericOrdinaryVertexParitySolverProgram]

/-- Exact-byte transport to the official dependent code. -/
noncomputable def rawCodeOrdinaryVertexParitySolverProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode (Option (List Bool))
      rawCodeBitEncoding OV_gaussianOrdinaryVertexParitySolver where
  run code := (numericOrdinaryVertexParitySolverProgram tables).run
    code.toNumeric
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        (numericOrdinaryVertexParitySolverProgram tables).run)
      (function := fun code : RawCode =>
        (numericOrdinaryVertexParitySolverProgram tables).run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact (numericOrdinaryVertexParitySolverProgram tables).outputSize
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        (numericOrdinaryVertexParitySolverProgram tables).run)
      (function := fun code : RawCode =>
        (numericOrdinaryVertexParitySolverProgram tables).run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact (numericOrdinaryVertexParitySolverProgram tables).polytime

/-- The vertex parity solver program solves the numeric incidence parity system of the raw code's
    charts. -/
@[simp] theorem rawCodeOrdinaryVertexParitySolverProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryVertexParitySolverProgram tables).run code =
      solveNumericIncidenceParity
        (numericOrdinaryVertexTargets tables code.toNumeric)
        (numericOrdinaryVertexEndpointPairs code.toNumeric) :=
  numericOrdinaryVertexParitySolverProgram_run tables code.toNumeric

/-- A successful solve prints exactly one occupation bit for every
public edge, whatever the row-port enumeration order. -/
theorem rawCodeOrdinaryVertexParitySolver_some_length
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : List Bool)
    (hresult :
      (rawCodeOrdinaryVertexParitySolverProgram tables).run
        code = some bits) :
    bits.length = code.edgeCount := by
  have hsolution :=
    solveNumericIncidenceParity_sound
      (numericOrdinaryVertexTargets tables code.toNumeric)
      (numericOrdinaryVertexEndpointPairs code.toNumeric)
      bits (by simpa only
        [rawCodeOrdinaryVertexParitySolverProgram_run] using
        hresult)
  rw [hsolution.1]
  have hrecords :=
    rawCodeOrdinaryVertexEndpointPairs_official
      code hleft hright
  rw [rawCodeOrdinaryVertexEndpointPairsProgram_run]
    at hrecords
  rw [hrecords]
  simp

end SymPlGH.Bridge.Gaussian
