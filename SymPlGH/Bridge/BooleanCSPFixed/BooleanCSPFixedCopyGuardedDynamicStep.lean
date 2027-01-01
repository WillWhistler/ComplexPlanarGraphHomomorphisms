module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyFirstDynamicStep
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Total source-paid Boolean copy replacement step

An immutable positive anchor makes the first-foreign circuit usable in
the zero-foreign idle branch. The complete CSP incidence code remains
in the encoded state. Both branches are standard polynomial-time TM2
programs, and the result agrees with the established semantic guarded
step for the printed fixed-palette substitution family.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

noncomputable abbrev BooleanCSPFixedCopyGuardedDynamicStep.Copies :=
  booleanDirectCopySignatures problem numbering
open BooleanCSPFixedCopyGuardedDynamicStep
noncomputable abbrev BooleanCSPFixedCopyGuardedDynamicStep.AnchorBits :=
  prodBitEncoding
    (positiveClosedPaletteHostBitEncoding P
      (Copies P problem numbering) [])
    (closedPalettePlaneCodeBitEncoding
      (P.palette.extend (Copies P problem numbering) []))
noncomputable abbrev BooleanCSPFixedCopyGuardedDynamicStep.ClosedBits :=
  closedPalettePlaneCodeBitEncoding
    (P.palette.extend (Copies P problem numbering) [])
noncomputable abbrev BooleanCSPFixedCopyGuardedDynamicStep.OutputBits :=
  prodBitEncoding (ClosedBits P problem numbering)
    (valueBitEncoding P)

/-- The positive anchor and current host share the fixed source word.
Only the current host changes during the bounded fold. -/
abbrev BooleanCSPPrintedSourceAnchoredHost :=
  { pair : RawCode × AnchoredHost P
      (Copies P problem numbering) [] //
    pair.1 = numbering.rawCode problem }

/-- The bit encoding of `BooleanCSPPrintedSourceAnchoredHost P problem numbering`. -/
noncomputable def booleanCSPPrintedSourceAnchoredHostBitEncoding :
    BitEncoding (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering) :=
  BitEncoding.restrict
    (prodBitEncoding rawCodeBitEncoding
      (AnchorBits P problem numbering))
    (fun pair => pair.1 = numbering.rawCode problem)

noncomputable def rawChoosePositivePacketProgram :
    Program (RawCode × AnchoredHost P
      (Copies P problem numbering) [])
      (RawCode × PositiveClosedPaletteHost P
        (Copies P problem numbering) [])
      (prodBitEncoding rawCodeBitEncoding
        (AnchorBits P problem numbering))
      (prodBitEncoding rawCodeBitEncoding
        (positiveClosedPaletteHostBitEncoding P
          (Copies P problem numbering) [])) :=
  (choosePositiveProgram P
    (Copies P problem numbering) []).mapSecond
      rawCodeBitEncoding

noncomputable def sourceAnchoredToPositiveProgram :
    Program (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering)
      (BooleanCSPPrintedSourcePositiveHost P
        problem numbering)
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering)
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering) := by
  let function := fun input :
      BooleanCSPPrintedSourceAnchoredHost P problem numbering =>
    (⟨(input.val.1,
        (choosePositiveProgram P
          (Copies P problem numbering) []).run input.val.2),
      input.property⟩ :
        BooleanCSPPrintedSourcePositiveHost P problem numbering)
  let raw := rawChoosePositivePacketProgram P problem numbering
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def positiveBranchProgram :
    Program (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering)
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []) × P.K)
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering)
      (OutputBits P problem numbering) :=
  (booleanCSPPrintedFirstDynamicStepProgram P
    signatureEncoding problem numbering right).comp
      (sourceAnchoredToPositiveProgram P problem numbering)

noncomputable def rawSourceAnchoredProgram :
    Program (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering)
      (RawCode × AnchoredHost P
        (Copies P problem numbering) [])
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering)
      (prodBitEncoding rawCodeBitEncoding
        (AnchorBits P problem numbering)) := by
  let raw := Program.identity
    (prodBitEncoding rawCodeBitEncoding
      (AnchorBits P problem numbering))
  exact {
    run := Subtype.val
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def anchoredProgram :
    Program (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering)
      (AnchoredHost P (Copies P problem numbering) [])
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering)
      (AnchorBits P problem numbering) :=
  (projectSecond rawCodeBitEncoding
    (AnchorBits P problem numbering)).comp
      (rawSourceAnchoredProgram P problem numbering)

noncomputable def currentProgram :
    Program (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering)
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []))
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering)
      (ClosedBits P problem numbering) :=
  (projectSecond
    (positiveClosedPaletteHostBitEncoding P
      (Copies P problem numbering) [])
    (ClosedBits P problem numbering)).comp
      (anchoredProgram P problem numbering)

noncomputable def idleBranchProgram :
    Program (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering)
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []) × P.K)
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering)
      (OutputBits P problem numbering) :=
  (currentProgram P problem numbering).fanout
    (constant
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering) (valueBitEncoding P) 1)

noncomputable def foreignBranchProgram :
    Program (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering) Bool
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering) boolBitEncoding :=
  (closedForeignPresentProgram P
    (Copies P problem numbering) []).comp
      (currentProgram P problem numbering)

noncomputable def rawGuardedDynamicStepProgram :
    Program (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering)
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []) × P.K)
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering)
      (OutputBits P problem numbering) :=
  (selectByBool (OutputBits P problem numbering)).comp
    ((foreignBranchProgram P problem numbering).fanout
      ((positiveBranchProgram P signatureEncoding problem numbering
        right).fanout
        (idleBranchProgram P problem numbering)))

/-- The source-paid total branch computes the semantic guarded step.
The anchor is used only to feed a valid word to the positive circuit
when the current host is already free of temporary labels. -/
theorem rawGuardedDynamicStepProgram_run
    (input : BooleanCSPPrintedSourceAnchoredHost P
      problem numbering) :
    (rawGuardedDynamicStepProgram P signatureEncoding
      problem numbering right).run input =
      (guardedStepProgram P (Copies P problem numbering) []
        (right.copyFamilyPrinted P problem numbering)).run input.val.2 := by
  by_cases hpositive : 0 <
      foreignVertexCount P.palette input.val.2.2.code
  · simp [rawGuardedDynamicStepProgram, foreignBranchProgram,
      positiveBranchProgram, sourceAnchoredToPositiveProgram,
      anchoredProgram, rawSourceAnchoredProgram, currentProgram,
      closedForeignPresentProgram, hpositive,
      guardedStepProgram_pos]
    simp [choosePositiveProgram, AnchoredHost.choosePositive,
      certifiedFirstForeignStepProgram, hpositive]
  · have hzero : foreignVertexCount P.palette
        input.val.2.2.code = 0 := Nat.eq_zero_of_not_pos hpositive
    simp [rawGuardedDynamicStepProgram, foreignBranchProgram,
      idleBranchProgram, anchoredProgram, rawSourceAnchoredProgram,
      currentProgram, closedForeignPresentProgram,
      guardedStepProgram_zero, hzero]

/-- The total standard TM2 step retains exact scalar semantics in
both the positive and idle branches. -/
noncomputable def booleanCSPPrintedGuardedDynamicStepProgram :
    Program (BooleanCSPPrintedSourceAnchoredHost P
      problem numbering)
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []) × P.K)
      (booleanCSPPrintedSourceAnchoredHostBitEncoding P
        problem numbering)
      (OutputBits P problem numbering) :=
  (rawGuardedDynamicStepProgram P signatureEncoding
    problem numbering right).transport
      (fun input =>
        (guardedStepProgram P (Copies P problem numbering) []
          (right.copyFamilyPrinted P problem numbering)).run input.val.2)
      (rawGuardedDynamicStepProgram_run P signatureEncoding
        problem numbering right)

end SymPlGH.Bridge
