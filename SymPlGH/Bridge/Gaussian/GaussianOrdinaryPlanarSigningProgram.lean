module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPolarProgram
public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySignedSparseData
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed planar signing from affine parity data

The plane face solver prints a linear mask for the public Koszul phase
on even flows. A second incidence solve supplies a base vector for the
bordered charts' vertex parities. It is allowed to have zero chart
coefficient. The exact polar row changes the even-flow mask into an
affine mask. The programs below are total and costed; when the vertex
system is inconsistent, they use the empty base list, and the signed
wire list still has exactly one entry per public edge.

The final Pfaffian term-expansion identity is not asserted here.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian


open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev B_gaussianOrdinaryPlanarSigningProgram := boolBitEncoding
abbrev LB_gaussianOrdinaryPlanarSigningProgram := listBitEncoding B_gaussianOrdinaryPlanarSigningProgram

noncomputable def ordinaryXorBitsProgram :
    Program (Bool × Bool) Bool
      (prodBitEncoding B_gaussianOrdinaryPlanarSigningProgram B_gaussianOrdinaryPlanarSigningProgram) B_gaussianOrdinaryPlanarSigningProgram :=
  ofFiniteDomain (prodBitEncoding B_gaussianOrdinaryPlanarSigningProgram B_gaussianOrdinaryPlanarSigningProgram) B_gaussianOrdinaryPlanarSigningProgram
    (fun bits => bits.1 ^^ bits.2)

private theorem ordinaryXorBitsProgram_run
    (first second : Bool) :
    ordinaryXorBitsProgram.run (first, second) =
      (first ^^ second) := by
  cases first <;> cases second <;> decide

variable {P : Presentation 2}

/-- The typed raw code and numeric code have identical physical
Boolean bytes. -/
noncomputable def rawCodeToNumericProgram :
    Program RawCode NumericCode rawCodeBitEncoding
      numericCodeBitEncoding where
  run := RawCode.toNumeric
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction := id)
      (function := RawCode.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact (Program.identity numericCodeBitEncoding).outputSize
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction := id)
      (function := RawCode.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact (Program.identity numericCodeBitEncoding).polytime

/-- The numeric program converts a raw code to its numeric form. -/
@[simp] theorem rawCodeToNumericProgram_run (code : RawCode) :
    rawCodeToNumericProgram.run code = code.toNumeric := rfl

/-- The official input's exact numeric code, via the checked alphabet
scanner and byte-identical raw/numeric representation. -/
noncomputable def planeInputOrdinaryNumericProgram
    (P : Presentation 2) :
    Program (PlaneInput P) NumericCode
      (planeInputBitEncoding P)
      numericCodeBitEncoding :=
  rawCodeToNumericProgram.comp
    (Program.ofPolytime
      (planeInputBitEncoding P) rawCodeBitEncoding Subtype.val
      (SymPlGH.Bridge.ClosedOfficialEncoding.planeInput_rawCode_polytime P))

/-- The numeric program converts a plane input to the numeric form of its code. -/
@[simp] theorem planeInputOrdinaryNumericProgram_run
    (P : Presentation 2) (input : PlaneInput P) :
    (planeInputOrdinaryNumericProgram P).run input =
      input.val.toNumeric := rfl

/-- The costed vertex parity solve, defaulting to an empty row when
inconsistent. The empty row is never claimed to satisfy the charts. -/
noncomputable def planeInputOrdinaryParityBaseProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) (List Bool)
      (planeInputBitEncoding P) LB_gaussianOrdinaryPlanarSigningProgram :=
  ((optionGetD LB_gaussianOrdinaryPlanarSigningProgram []).comp
    (rawCodeOrdinaryVertexParitySolverProgram tables)).comp
      (Program.ofPolytime
        (planeInputBitEncoding P) rawCodeBitEncoding Subtype.val
        (SymPlGH.Bridge.ClosedOfficialEncoding.planeInput_rawCode_polytime P))

/-- The parity base program computes the parity base of a plane input. -/
@[simp] theorem planeInputOrdinaryParityBaseProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryParityBaseProgram tables).run input =
      ((rawCodeOrdinaryVertexParitySolverProgram tables).run
        input.val).getD [] := rfl

/-- Correct the planar even-flow mask by the complete polar row.
The first row supplies the physical length, so the result is total
also when vertex parity elimination has no solution. -/
noncomputable def planeInputOrdinaryAffineMaskProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) (List Bool)
      (planeInputBitEncoding P) LB_gaussianOrdinaryPlanarSigningProgram :=
  boolRowXorPaddedProgram.comp
    ((planeInputOrdinaryPlanarFaceMaskProgram P).fanout
      (numericOrdinaryPolarRowProgram.comp
        ((planeInputOrdinaryNumericProgram P).fanout
          (planeInputOrdinaryParityBaseProgram tables))))

/-- The affine mask program computes the affine mask. -/
@[simp] theorem planeInputOrdinaryAffineMaskProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryAffineMaskProgram tables).run input =
      boolRowXorPadded
        ((planeInputOrdinaryPlanarFaceMaskProgram P).run input)
        (numericOrdinaryPolarRow input.val.toNumeric
          ((planeInputOrdinaryParityBaseProgram tables).run input)) := by
  simp only [planeInputOrdinaryAffineMaskProgram,
    Program.comp_run, Program.fanout_run,
    boolRowXorPaddedProgram_run,
    numericOrdinaryPolarRowProgram_run,
    planeInputOrdinaryNumericProgram_run]

/-- Every printed signing row has exactly one Boolean per public edge,
including the inconsistent vertex-parity branch. -/
theorem planeInputOrdinaryAffineMaskProgram_length
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    ((planeInputOrdinaryAffineMaskProgram tables).run
      input).length = input.val.edgeCount := by
  rw [planeInputOrdinaryAffineMaskProgram_run]
  simp only [boolRowXorPadded, List.length_mapIdx]
  obtain ⟨_, hrun, hlength, _⟩ :=
    planeInputOrdinaryPlanarFaceMask_run P input
  rw [hrun]
  exact hlength

/-- The affine-phase bit is `q(base) + mask(base)` over `ZMod 2`.
Its meaning is established for successful vertex solves below. -/
noncomputable def planeInputOrdinaryAffinePhaseProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) Bool
      (planeInputBitEncoding P) B_gaussianOrdinaryPlanarSigningProgram := by
  let base := planeInputOrdinaryParityBaseProgram tables
  let signed := planeInputOrdinaryAffineMaskProgram tables
  let qbase := numericOrdinaryKoszulPhaseProgram.comp
    ((planeInputOrdinaryNumericProgram P).fanout base)
  let dot := boolDotProgram.comp (signed.fanout base)
  exact ordinaryXorBitsProgram.comp (qbase.fanout dot)

/-- The affine phase program computes the affine phase. -/
@[simp] theorem planeInputOrdinaryAffinePhaseProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryAffinePhaseProgram tables).run input =
      (numericOrdinaryKoszulPhase input.val.toNumeric
          ((planeInputOrdinaryParityBaseProgram tables).run input) ^^
        boolDot
          ((planeInputOrdinaryAffineMaskProgram tables).run input)
          ((planeInputOrdinaryParityBaseProgram tables).run input)) := by
  simp only [planeInputOrdinaryAffinePhaseProgram,
    Program.comp_run, Program.fanout_run,
    ordinaryXorBitsProgram_run,
    numericOrdinaryKoszulPhaseProgram_run,
    boolDotProgram_run,
    planeInputOrdinaryNumericProgram_run]

/-- The sign of the all-unoccupied wire matching adds the sum of
the printed edge sign bits. This is the phase to use if a later
Pfaffian term-expansion proof validates the current matrix order. -/
noncomputable def planeInputOrdinaryPfaffianPhaseProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P) Bool
      (planeInputBitEncoding P) B_gaussianOrdinaryPlanarSigningProgram := by
  let affine := planeInputOrdinaryAffinePhaseProgram tables
  let signed := planeInputOrdinaryAffineMaskProgram tables
  exact ordinaryXorBitsProgram.comp
    (affine.fanout (xorFramedListProgram.comp signed))

/-- The Pfaffian phase program computes the Pfaffian phase. -/
@[simp] theorem planeInputOrdinaryPfaffianPhaseProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryPfaffianPhaseProgram tables).run input =
      ((planeInputOrdinaryAffinePhaseProgram tables).run input ^^
        (((planeInputOrdinaryAffineMaskProgram tables).run input).foldl
          Bool.xor false)) := by
  simp only [planeInputOrdinaryPfaffianPhaseProgram,
    Program.comp_run, Program.fanout_run,
    ordinaryXorBitsProgram_run, xorFramedListProgram_run]

end SymPlGH.Bridge.Gaussian
