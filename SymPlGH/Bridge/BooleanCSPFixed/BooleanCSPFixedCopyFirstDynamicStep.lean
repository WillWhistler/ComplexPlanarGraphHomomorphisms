module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopySelectedDynamicStep
public import SymPlGH.Bridge.Gadget.GadgetGuardedStepMachine

/-!
# First foreign Boolean copy substitution from a paid source

The complete public incidence code accompanies the current positive
extended-palette host. The scanner chooses the first foreign physical
vertex, the dynamic printer supplies its actual fixed-palette spider,
and checked insertion returns the next certified closed host. The
source equality certificate adds no encoded bits.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

noncomputable abbrev BooleanCSPFixedCopyFirstDynamicStep.Copies :=
  booleanDirectCopySignatures problem numbering
open BooleanCSPFixedCopyFirstDynamicStep
noncomputable abbrev BooleanCSPFixedCopyFirstDynamicStep.PositiveBits :=
  positiveClosedPaletteHostBitEncoding P (Copies P problem numbering) []
noncomputable abbrev BooleanCSPFixedCopyFirstDynamicStep.ClosedBits :=
  closedPalettePlaneCodeBitEncoding
    (P.palette.extend (Copies P problem numbering) [])
noncomputable abbrev ForeignBits :=
  foreignSelectedHostBitEncoding P (Copies P problem numbering) []
noncomputable abbrev SourceSelectedBits :=
  booleanCSPPrintedSourceSelectedHostBitEncoding P problem numbering

/-- A physically present source word and a positive current host. The
source word is identified with the CSP incidence code by an erased
proof, while the current host is allowed to change. -/
abbrev BooleanCSPPrintedSourcePositiveHost :=
  { pair : RawCode × PositiveClosedPaletteHost P
      (Copies P problem numbering) [] //
    pair.1 = numbering.rawCode problem }

/-- The bit encoding of `BooleanCSPPrintedSourcePositiveHost P problem numbering`. -/
noncomputable def booleanCSPPrintedSourcePositiveHostBitEncoding :
    BitEncoding (BooleanCSPPrintedSourcePositiveHost P
      problem numbering) :=
  BitEncoding.restrict
    (prodBitEncoding rawCodeBitEncoding
      (PositiveBits P problem numbering))
    (fun pair => pair.1 = numbering.rawCode problem)

noncomputable def positiveToForeignProgram :
    Program (PositiveClosedPaletteHost P
      (Copies P problem numbering) [])
      (PositiveForeignHost P (Copies P problem numbering) [])
      (PositiveBits P problem numbering)
      (positiveForeignHostBitEncoding P
        (Copies P problem numbering) []) := by
  let function := PositiveClosedPaletteHost.toPositiveForeignHost P
    (Copies P problem numbering) []
  let raw := Program.identity (PositiveBits P problem numbering)
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding id
      function (by intro input; rfl) (by intro input; rfl)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding id
      function (by intro input; rfl) (by intro input; rfl)
      raw.polytime }

noncomputable def rawFirstSelectedProgram :
    Program (RawCode × PositiveClosedPaletteHost P
      (Copies P problem numbering) [])
      (RawCode × ForeignSelectedHost P
        (Copies P problem numbering) [])
      (prodBitEncoding rawCodeBitEncoding
        (PositiveBits P problem numbering))
      (prodBitEncoding rawCodeBitEncoding
        (ForeignBits P problem numbering)) :=
  ((firstForeignSelectedHostProgram P
      (Copies P problem numbering) []).comp
      (positiveToForeignProgram P problem numbering)).mapSecond
        rawCodeBitEncoding

/-- This selected-host packet is obtained by scanning the current
positive host, with the complete original source still present. -/
noncomputable def BooleanCSPPrintedSourcePositiveHost.firstSelected
    (input : BooleanCSPPrintedSourcePositiveHost P
      problem numbering) :
    BooleanCSPPrintedSourceSelectedHost P problem numbering :=
  ⟨(input.val.1,
      (input.val.2.toPositiveForeignHost P
        (Copies P problem numbering) []).firstSelected P
          (Copies P problem numbering) []),
    input.property⟩

/-- The program performing the first copy substitution of a printed positive host. -/
noncomputable def booleanCSPPrintedFirstSelectedProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P
      problem numbering)
      (BooleanCSPPrintedSourceSelectedHost P problem numbering)
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (SourceSelectedBits P problem numbering) := by
  let function := BooleanCSPPrintedSourcePositiveHost.firstSelected
    P problem numbering
  let raw := rawFirstSelectedProgram P problem numbering
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def rawFirstDynamicStepProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P
      problem numbering)
      (LabelledCode (fun _ => Bool × ℕ) × P.K)
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (prodBitEncoding closedLabelledRawBackedBitEncoding
        (valueBitEncoding P)) :=
  (booleanCSPPrintedSourceReplacementStepProgram P
    signatureEncoding problem numbering right).comp
      (booleanCSPPrintedFirstSelectedProgram P problem numbering)

/-- The actual source-paid first-foreign machine has the same output
word and scalar as the semantic printed substitution family. -/
theorem rawFirstDynamicStepProgram_run
    (input : BooleanCSPPrintedSourcePositiveHost P
      problem numbering) :
    (rawFirstDynamicStepProgram P signatureEncoding
      problem numbering right).run input =
      let family := right.copyFamilyPrinted P problem numbering
      let positive := input.val.2
      ((positive.step P (Copies P problem numbering) [] family).1.code,
        (positive.step P (Copies P problem numbering) [] family).2) := by
  rw [rawFirstDynamicStepProgram, Program.comp_run,
    booleanCSPPrintedSourceReplacementStepProgram_run]
  rfl

/-- A standard TM2 performs the first replacement and returns a
certified closed host with the source-paid gadget's exact scalar. -/
noncomputable def booleanCSPPrintedFirstDynamicStepProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P
      problem numbering)
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []) × P.K)
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (prodBitEncoding (ClosedBits P problem numbering)
        (valueBitEncoding P)) := by
  let family := right.copyFamilyPrinted P problem numbering
  let function := fun input :
      BooleanCSPPrintedSourcePositiveHost P problem numbering =>
    input.val.2.step P (Copies P problem numbering) [] family
  let raw := rawFirstDynamicStepProgram P signatureEncoding
    problem numbering right
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding id
      function (by intro input; rfl)
      (by intro input; rw [rawFirstDynamicStepProgram_run]; rfl)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding id
      function (by intro input; rfl)
      (by intro input; rw [rawFirstDynamicStepProgram_run]; rfl)
      raw.polytime }

/-- The first dynamic step program performs the first replacement step. -/
@[simp] theorem booleanCSPPrintedFirstDynamicStepProgram_run
    (input : BooleanCSPPrintedSourcePositiveHost P
      problem numbering) :
    (booleanCSPPrintedFirstDynamicStepProgram P signatureEncoding
      problem numbering right).run input =
      input.val.2.step P (Copies P problem numbering) []
        (right.copyFamilyPrinted P problem numbering) := rfl

end SymPlGH.Bridge
