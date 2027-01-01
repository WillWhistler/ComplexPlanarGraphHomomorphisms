module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyGuardedDynamicStep
public import SymPlGH.Bridge.Gadget.GadgetFactorFoldInvariant
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Source-paid finite Boolean copy substitution fold

The threaded state contains the complete original incidence word, the
unchanged positive anchor, and the current certified extended-palette
host. One unit marker triggers one source-paid guarded replacement.
The driver is a physically framed list. The standard TM2 fold requires
an explicit polynomial bound on every intermediate encoded state;
this module keeps that obligation as a stated resource hypothesis.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable (P : Presentation 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

noncomputable abbrev BooleanCSPFixedCopyDynamicFold.Copies :=
  booleanDirectCopySignatures problem numbering
open BooleanCSPFixedCopyDynamicFold
noncomputable abbrev BooleanCSPFixedCopyDynamicFold.State :=
  BooleanCSPPrintedSourceAnchoredHost P problem numbering
noncomputable abbrev BooleanCSPFixedCopyDynamicFold.StateBits :=
  booleanCSPPrintedSourceAnchoredHostBitEncoding P problem numbering
noncomputable abbrev AnchoredBits :=
  prodBitEncoding
    (positiveClosedPaletteHostBitEncoding P
      (Copies P problem numbering) [])
    (closedPalettePlaneCodeBitEncoding
      (P.palette.extend (Copies P problem numbering) []))
noncomputable abbrev BooleanCSPFixedCopyDynamicFold.ClosedBits :=
  closedPalettePlaneCodeBitEncoding
    (P.palette.extend (Copies P problem numbering) [])

/-- One marker preserves the source and anchor and updates the current
host by the source-paid guarded replacement. -/
noncomputable def BooleanCSPPrintedSourceAnchoredHost.step
    (input : State P problem numbering) :
    State P problem numbering :=
  ⟨(input.val.1,
      (input.val.2.1,
        ((booleanCSPPrintedGuardedDynamicStepProgram P
          signatureEncoding problem numbering right).run input).1)),
    input.property⟩

noncomputable def stateUnderlyingProgram :
    Program (State P problem numbering)
      (RawCode × AnchoredHost P (Copies P problem numbering) [])
      (StateBits P problem numbering)
      (prodBitEncoding rawCodeBitEncoding
        (AnchoredBits P problem numbering)) := by
  let raw := Program.identity
    (prodBitEncoding rawCodeBitEncoding
      (AnchoredBits P problem numbering))
  exact {
    run := Subtype.val
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def rawStateStepProgram :
    Program (State P problem numbering)
      (RawCode × AnchoredHost P (Copies P problem numbering) [])
      (StateBits P problem numbering)
      (prodBitEncoding rawCodeBitEncoding
        (AnchoredBits P problem numbering)) := by
  let source : Program _ RawCode _ rawCodeBitEncoding :=
    (projectFirst rawCodeBitEncoding
      (AnchoredBits P problem numbering)).comp
        (stateUnderlyingProgram P problem numbering)
  let anchored : Program _
      (AnchoredHost P (Copies P problem numbering) []) _
      (AnchoredBits P problem numbering) :=
    (projectSecond rawCodeBitEncoding
      (AnchoredBits P problem numbering)).comp
        (stateUnderlyingProgram P problem numbering)
  let anchor : Program _
      (PositiveClosedPaletteHost P
        (Copies P problem numbering) []) _
      (positiveClosedPaletteHostBitEncoding P
        (Copies P problem numbering) []) :=
    (projectFirst
      (positiveClosedPaletteHostBitEncoding P
        (Copies P problem numbering) [])
      (ClosedBits P problem numbering)).comp anchored
  let next : Program _
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) [])) _
      (ClosedBits P problem numbering) :=
    (projectFirst (ClosedBits P problem numbering)
      (valueBitEncoding P)).comp
        (booleanCSPPrintedGuardedDynamicStepProgram P
          signatureEncoding problem numbering right)
  exact source.fanout (anchor.fanout next)

/-- A standard TM2 transforms the source-carrying state; the erased
proof that the source remains fixed changes no output bytes. -/
noncomputable def booleanCSPPrintedSourceStateStepProgram :
    Program (State P problem numbering)
      (State P problem numbering)
      (StateBits P problem numbering)
      (StateBits P problem numbering) := by
  let function := BooleanCSPPrintedSourceAnchoredHost.step
    P signatureEncoding problem numbering right
  let raw := rawStateStepProgram P signatureEncoding problem numbering right
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding id
      function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding id
      function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- The unit entry is a physical iteration marker; no computation is
hidden in its content. -/
noncomputable def booleanCSPPrintedSourceMarkerStepProgram :
    Program (State P problem numbering × Unit)
      (State P problem numbering)
      (prodBitEncoding (StateBits P problem numbering)
        unitBitEncoding)
      (StateBits P problem numbering) :=
  (booleanCSPPrintedSourceStateStepProgram P
    signatureEncoding problem numbering right).comp
      (projectFirst (StateBits P problem numbering) unitBitEncoding)

/-- The marker step program performs one copy replacement step. -/
@[simp] theorem booleanCSPPrintedSourceMarkerStepProgram_run
    (input : State P problem numbering) (marker : Unit) :
    (booleanCSPPrintedSourceMarkerStepProgram P
      signatureEncoding problem numbering right).run
        (input, marker) =
      input.step P signatureEncoding problem numbering right := rfl

/-- A polynomial intermediate-state envelope for the physically
source-carrying fold. The cap counts the encoded incidence source,
initial host, anchor, and framed unit driver. -/
def BooleanCSPPrintedSourceFoldCap
    (constant exponent : ℕ) : Prop :=
  IntermediateStateSizeBound
    (StateBits P problem numbering) unitBitEncoding
    (booleanCSPPrintedSourceMarkerStepProgram P
      signatureEncoding problem numbering right).run
    (monomialMajorant constant exponent)

/-- The standard threaded TM2 fold, conditional on its explicit
uniform source-paid intermediate-word cap. -/
noncomputable def booleanCSPPrintedSourceFoldProgram
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent) :
    Program (State P problem numbering × List Unit)
      (State P problem numbering)
      (inputEncoding (StateBits P problem numbering)
        unitBitEncoding)
      (StateBits P problem numbering) :=
  threadedListFold (StateBits P problem numbering)
    unitBitEncoding
    (booleanCSPPrintedSourceMarkerStepProgram P
      signatureEncoding problem numbering right)
    constant exponent hcap

/-- The fold program iterates the copy replacement steps. -/
@[simp] theorem booleanCSPPrintedSourceFoldProgram_run
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent)
    (input : State P problem numbering) (driver : List Unit) :
    (booleanCSPPrintedSourceFoldProgram P signatureEncoding
      problem numbering right constant exponent hcap).run
        (input, driver) =
      stateAfter
        (booleanCSPPrintedSourceMarkerStepProgram P
          signatureEncoding problem numbering right).run
        input driver := rfl

/-- At every prefix, the dynamically printed current host agrees
exactly with the current host of the established semantic factor fold.
The factor list is irrelevant because each printed replacement has
scalar one, but it is quantified over here to match the generic fold. -/
theorem booleanCSPPrintedSourceStateAfter_semantic
    (initial : State P problem numbering)
    (factors : List P.K) (driver : List Unit) :
    (stateAfter
      (booleanCSPPrintedSourceMarkerStepProgram P
        signatureEncoding problem numbering right).run
      initial driver).val.2 =
      (guardedFactorStateAfter P
        (Copies P problem numbering) []
        (right.copyFamilyPrinted P problem numbering)
        (initial.val.2, factors) driver).1 := by
  induction driver generalizing initial factors with
  | nil => rfl
  | cons marker rest ih =>
      let family := right.copyFamilyPrinted P problem numbering
      let next := (guardedStepProgram P
        (Copies P problem numbering) [] family).run initial.val.2
      have hstep :
          (initial.step P signatureEncoding problem numbering right).val.2 =
            (initial.val.2.1, next.1) := by
        rfl
      change
        (stateAfter
          (booleanCSPPrintedSourceMarkerStepProgram P
            signatureEncoding problem numbering right).run
          (initial.step P signatureEncoding problem numbering right)
          rest).val.2 =
        (guardedFactorStateAfter P
          (Copies P problem numbering) [] family
          (((initial.val.2.1, next.1), next.2⁻¹ :: factors))
          rest).1
      rw [ih (initial.step P signatureEncoding problem numbering right)
        (next.2⁻¹ :: factors), hstep]

/-- With a supplied cap, the source-paid fold's code is the semantic
factor fold's current code at the same physically supplied driver. -/
theorem booleanCSPPrintedSourceFoldProgram_semantic
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent)
    (initial : State P problem numbering)
    (driver : List Unit) :
    ((booleanCSPPrintedSourceFoldProgram P signatureEncoding
      problem numbering right constant exponent hcap).run
        (initial, driver)).val.2 =
      (guardedFactorStateAfter P
        (Copies P problem numbering) []
        (right.copyFamilyPrinted P problem numbering)
        (initial.val.2, []) driver).1 := by
  rw [booleanCSPPrintedSourceFoldProgram_run]
  exact booleanCSPPrintedSourceStateAfter_semantic P
    signatureEncoding problem numbering right initial [] driver

/-- The initial positive host is retained as anchor and current host,
with its complete original incidence word. -/
noncomputable def BooleanCSPPrintedSourcePositiveHost.initialState
    (input : BooleanCSPPrintedSourcePositiveHost P problem numbering) :
    State P problem numbering :=
  ⟨(input.val.1, (input.val.2, input.val.2.val)), input.property⟩

noncomputable def positiveUnderlyingProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P problem numbering)
      (RawCode × PositiveClosedPaletteHost P
        (Copies P problem numbering) [])
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (prodBitEncoding rawCodeBitEncoding
        (positiveClosedPaletteHostBitEncoding P
          (Copies P problem numbering) [])) := by
  let raw := Program.identity
    (prodBitEncoding rawCodeBitEncoding
      (positiveClosedPaletteHostBitEncoding P
        (Copies P problem numbering) []))
  exact {
    run := Subtype.val
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def positiveSourceProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P problem numbering)
      RawCode
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering) rawCodeBitEncoding :=
  (projectFirst rawCodeBitEncoding
    (positiveClosedPaletteHostBitEncoding P
      (Copies P problem numbering) [])).comp
      (positiveUnderlyingProgram P problem numbering)

noncomputable def positiveHostProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P problem numbering)
      (PositiveClosedPaletteHost P
        (Copies P problem numbering) [])
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (positiveClosedPaletteHostBitEncoding P
        (Copies P problem numbering) []) :=
  (projectSecond rawCodeBitEncoding
    (positiveClosedPaletteHostBitEncoding P
      (Copies P problem numbering) [])).comp
      (positiveUnderlyingProgram P problem numbering)

noncomputable def positiveClosedProgram :
    Program (PositiveClosedPaletteHost P
      (Copies P problem numbering) [])
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []))
      (positiveClosedPaletteHostBitEncoding P
        (Copies P problem numbering) [])
      (ClosedBits P problem numbering) := by
  let raw := Program.identity (ClosedBits P problem numbering)
  exact {
    run := Subtype.val
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def rawInitialStateProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P problem numbering)
      (RawCode × AnchoredHost P (Copies P problem numbering) [])
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (prodBitEncoding rawCodeBitEncoding
        (AnchoredBits P problem numbering)) :=
  (positiveSourceProgram P problem numbering).fanout
    ((positiveHostProgram P problem numbering).fanout
      ((positiveClosedProgram P problem numbering).comp
        (positiveHostProgram P problem numbering)))

/-- The program computing the initial fold state of a printed positive host. -/
noncomputable def booleanCSPPrintedSourceInitialStateProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P problem numbering)
      (State P problem numbering)
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (StateBits P problem numbering) := by
  let function := BooleanCSPPrintedSourcePositiveHost.initialState
    P problem numbering
  let raw := rawInitialStateProgram P problem numbering
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding id
      function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding id
      function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

noncomputable def BooleanCSPFixedCopyDynamicFold.positiveHostCodeProgram :
    Program (PositiveClosedPaletteHost P
      (Copies P problem numbering) [])
      (Diagram.LabelledCode (fun _ => Bool × ℕ))
      (positiveClosedPaletteHostBitEncoding P
        (Copies P problem numbering) [])
      closedLabelledRawBackedBitEncoding := by
  let raw := Program.identity closedLabelledRawBackedBitEncoding
  exact {
    run := fun host => host.val.code
    outputSize := PolynomialOutputSize.transport_encoding
      (fun host : PositiveClosedPaletteHost P
        (Copies P problem numbering) [] => host.val.code)
      (fun host : PositiveClosedPaletteHost P
        (Copies P problem numbering) [] => host.val.code)
      (by intro host; rfl) (by intro host; rfl)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (fun host : PositiveClosedPaletteHost P
        (Copies P problem numbering) [] => host.val.code)
      (fun host : PositiveClosedPaletteHost P
        (Copies P problem numbering) [] => host.val.code)
      (by intro host; rfl) (by intro host; rfl)
      raw.polytime }

noncomputable def sourceForeignDriverProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P problem numbering)
      (List Unit)
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (listBitEncoding unitBitEncoding) :=
  (foreignMarkerProgram P.palette).comp
    ((positiveHostCodeProgram P problem numbering).comp
      (positiveHostProgram P problem numbering))

/-- The input assembler writes exactly one physical unit marker per
initial foreign vertex, including repeated scopes and isolated source
variables through the public incidence representation. -/
noncomputable def booleanCSPPrintedSourceFoldInputProgram :
    Program (BooleanCSPPrintedSourcePositiveHost P problem numbering)
      (State P problem numbering × List Unit)
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (inputEncoding (StateBits P problem numbering)
        unitBitEncoding) :=
  (booleanCSPPrintedSourceInitialStateProgram P problem numbering).fanout
    (sourceForeignDriverProgram P problem numbering)

/-- The fold input program pairs the initial state with the markers. -/
@[simp] theorem booleanCSPPrintedSourceFoldInputProgram_run
    (input : BooleanCSPPrintedSourcePositiveHost P
      problem numbering) :
    (booleanCSPPrintedSourceFoldInputProgram P
      problem numbering).run input =
      (input.initialState P problem numbering,
        (foreignMarkerProgram P.palette).run input.val.2.val.code) := rfl

/-- Complete source-wide source-paid fold from a positive physical
host, conditional on the stated uniform polynomial prefix cap. -/
noncomputable def booleanCSPPrintedPositiveSourceFoldProgram
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent) :
    Program (BooleanCSPPrintedSourcePositiveHost P
      problem numbering)
      (State P problem numbering)
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (StateBits P problem numbering) :=
  (booleanCSPPrintedSourceFoldProgram P signatureEncoding
    problem numbering right constant exponent hcap).comp
      (booleanCSPPrintedSourceFoldInputProgram P problem numbering)

/-- The positive source fold agrees on its entire current certified
host with the established complete finite semantic elimination. -/
theorem booleanCSPPrintedPositiveSourceFoldProgram_semantic
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent)
    (input : BooleanCSPPrintedSourcePositiveHost P
      problem numbering) :
    ((booleanCSPPrintedPositiveSourceFoldProgram P
      signatureEncoding problem numbering right
      constant exponent hcap).run input).val.2.2 =
      (positiveFactorFoldOutput P
        (Copies P problem numbering) []
        (right.copyFamilyPrinted P problem numbering)
        input.val.2).1.2 := by
  rw [booleanCSPPrintedPositiveSourceFoldProgram,
    Program.comp_run,
    booleanCSPPrintedSourceFoldInputProgram_run]
  have h := booleanCSPPrintedSourceFoldProgram_semantic P
    signatureEncoding problem numbering right
    constant exponent hcap
    (input.initialState P problem numbering)
    ((foreignMarkerProgram P.palette).run input.val.2.val.code)
  have hsemantic :=
    positiveFactorFoldOutput_eq_foreignMarkerDriver P
      (Copies P problem numbering) []
      (right.copyFamilyPrinted P problem numbering) input.val.2
  exact congrArg Prod.snd (h.trans (congrArg Prod.fst hsemantic.symm))

/-- After the fold no foreign vertices remain. -/
theorem booleanCSPPrintedPositiveSourceFoldProgram_zero
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent)
    (input : BooleanCSPPrintedSourcePositiveHost P
      problem numbering) :
    foreignVertexCount P.palette
      ((booleanCSPPrintedPositiveSourceFoldProgram P
        signatureEncoding problem numbering right
        constant exponent hcap).run input).val.2.2.code = 0 := by
  rw [booleanCSPPrintedPositiveSourceFoldProgram_semantic]
  exact positiveFactorFoldOutput_zero P
    (Copies P problem numbering) []
    (right.copyFamilyPrinted P problem numbering) input.val.2

/-- The final zero-foreign host is reinterpreted over the original
fixed palette, with identical physical code and no inserted data. -/
noncomputable def BooleanCSPPrintedSourcePositiveHost.final
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent)
    (input : BooleanCSPPrintedSourcePositiveHost P
      problem numbering) : ClosedPalettePlaneCode P.palette :=
  (((booleanCSPPrintedPositiveSourceFoldProgram P
    signatureEncoding problem numbering right
    constant exponent hcap).run input).val.2.2).baseOfZeroForeign
      P (Copies P problem numbering) []
      (booleanCSPPrintedPositiveSourceFoldProgram_zero P
        signatureEncoding problem numbering right
        constant exponent hcap input)

private theorem closedPalettePlaneCode_ext
    {K : Type} {d : ℕ} {palette : Palette K d}
    {first second : ClosedPalettePlaneCode palette}
    (hcode : first.code = second.code) : first = second := by
  cases first with
  | mk firstCode firstPlane firstClosed =>
    cases second with
    | mk secondCode secondPlane secondClosed =>
      cases hcode
      rfl

/-- The final code is exactly the established semantic finite
elimination's final code, including its circle and label fields. -/
theorem BooleanCSPPrintedSourcePositiveHost.final_eq_semantic
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent)
    (input : BooleanCSPPrintedSourcePositiveHost P
      problem numbering) :
    input.final P signatureEncoding problem numbering right
      constant exponent hcap =
      positiveFactorFoldFinal P
        (Copies P problem numbering) []
        (right.copyFamilyPrinted P problem numbering)
        input.val.2 := by
  apply closedPalettePlaneCode_ext
  change
    ((booleanCSPPrintedPositiveSourceFoldProgram P
      signatureEncoding problem numbering right
      constant exponent hcap).run input).val.2.2.code =
    (positiveFactorFoldOutput P
      (Copies P problem numbering) []
      (right.copyFamilyPrinted P problem numbering)
      input.val.2).1.2.code
  exact congrArg ClosedPalettePlaneCode.code
    (booleanCSPPrintedPositiveSourceFoldProgram_semantic P
    signatureEncoding problem numbering right
    constant exponent hcap input)

noncomputable def stateCurrentProgram :
    Program (State P problem numbering)
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []))
      (StateBits P problem numbering)
      (ClosedBits P problem numbering) :=
  (projectSecond
    (positiveClosedPaletteHostBitEncoding P
      (Copies P problem numbering) [])
    (ClosedBits P problem numbering)).comp
    ((projectSecond rawCodeBitEncoding
      (AnchoredBits P problem numbering)).comp
      (stateUnderlyingProgram P problem numbering))

noncomputable def positiveSourceCurrentProgram
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent) :
    Program (BooleanCSPPrintedSourcePositiveHost P problem numbering)
      (ClosedPalettePlaneCode
        (P.palette.extend (Copies P problem numbering) []))
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (ClosedBits P problem numbering) :=
  (stateCurrentProgram P problem numbering).comp
    (booleanCSPPrintedPositiveSourceFoldProgram P
      signatureEncoding problem numbering right
      constant exponent hcap)

/-- The source-paid finite fold prints the complete final certified
fixed-palette code, conditional only on the explicit polynomial
intermediate-state cap. -/
noncomputable def booleanCSPPrintedPositiveSourceFinalProgram
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent) :
    Program (BooleanCSPPrintedSourcePositiveHost P problem numbering)
      (ClosedPalettePlaneCode P.palette)
      (booleanCSPPrintedSourcePositiveHostBitEncoding P
        problem numbering)
      (closedPalettePlaneCodeBitEncoding P.palette) := by
  let function := BooleanCSPPrintedSourcePositiveHost.final P
    signatureEncoding problem numbering right constant exponent hcap
  let raw := positiveSourceCurrentProgram P signatureEncoding
    problem numbering right constant exponent hcap
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding id
      function (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding id
      function (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- The final program of the dynamic fold computes the printed positive source. -/
@[simp] theorem booleanCSPPrintedPositiveSourceFinalProgram_run
    (constant exponent : ℕ)
    (hcap : BooleanCSPPrintedSourceFoldCap P signatureEncoding
      problem numbering right constant exponent)
    (input : BooleanCSPPrintedSourcePositiveHost P
      problem numbering) :
    (booleanCSPPrintedPositiveSourceFinalProgram P
      signatureEncoding problem numbering right
      constant exponent hcap).run input =
      positiveFactorFoldFinal P
        (Copies P problem numbering) []
        (right.copyFamilyPrinted P problem numbering)
        input.val.2 :=
  input.final_eq_semantic P signatureEncoding problem numbering
    right constant exponent hcap

end SymPlGH.Bridge
