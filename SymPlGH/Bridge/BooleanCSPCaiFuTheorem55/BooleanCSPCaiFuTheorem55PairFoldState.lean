module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PairSize
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Certified intermediate state for four-port powers

The state carries both the printed physical palette-label code and
its unary chronological prefix. The prefix pays for every copy even
when a boundary code has a compact circle-count field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

abbrev BooleanCSPCaiFuTheorem55PairFoldState.FourCode :=
  PaletteLabelledOpenBoundary palette (fun _ : Fin 4 => false)
open BooleanCSPCaiFuTheorem55PairFoldState

abbrev BooleanCSPCaiFuTheorem55PairFoldState.FourBits : BitEncoding (FourCode (palette := palette)) :=
  paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 4 => false)

/-- Proof-erased physical state with a paid unary copy prefix. -/
abbrev CaiFuFourPowerState
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :=
  { payload : List Unit × FourCode (palette := palette) //
    payload.2 = PaletteLabelledOpenBoundary.ofBoundary
      (caiFuFourPowerBoundary caps source payload.1.length) }

/-- The bit encoding of `CaiFuFourPowerState caps source`. -/
def caiFuFourPowerStateEncoding
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    BitEncoding (CaiFuFourPowerState caps source) :=
  BitEncoding.restrict
    (prodBitEncoding (listBitEncoding unitBitEncoding)
      (FourBits (palette := palette))) _

/-- The zero-prefix state contains the original actual four-port
source, with its complete palette-label certificate. -/
def caiFuFourPowerInitialState
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    CaiFuFourPowerState caps source :=
  ⟨([], PaletteLabelledOpenBoundary.ofBoundary source), rfl⟩

/-- One semantic paid copy step, preserving the exact physical
power-chain certificate for the new prefix. -/
def caiFuFourPowerStateStep
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (state : CaiFuFourPowerState caps source) (marker : Unit) :
    CaiFuFourPowerState caps source := by
  refine ⟨(state.val.1 ++ [marker],
      (caiFuFourPairLabelStepProgram (caiFuFourRotateTwo source)
        (caps.cap false) (caps.cap false)).run state.val.2), ?_⟩
  rw [state.property]
  rw [caiFuFourPairLabelStepProgram_ofBoundary]
  simp only [List.length_append, List.length_singleton]
  rfl

/-- Its public one-step printer updates both the framed unary prefix
and the exact physical label code using standard TM2 components. -/
def caiFuFourPowerStateStepProgram
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    Program (CaiFuFourPowerState caps source × Unit)
      (CaiFuFourPowerState caps source)
      (stepInputEncoding (caiFuFourPowerStateEncoding caps source)
        unitBitEncoding)
      (caiFuFourPowerStateEncoding caps source) := by
  let L := listBitEncoding unitBitEncoding
  let G := FourBits (palette := palette)
  let S := prodBitEncoding L G
  let U := unitBitEncoding
  let I := prodBitEncoding S U
  let prefixProgram : Program ((List Unit × FourCode (palette := palette)) × Unit)
      (List Unit × Unit) I (prodBitEncoding L U) :=
    (projectFirst L G).mapFirst U
  let appended := (appendSingletonFramedList U).comp prefixProgram
  let oldCode : Program ((List Unit × FourCode (palette := palette)) × Unit)
      (FourCode (palette := palette)) I G :=
    (projectSecond L G).comp (projectFirst S U)
  let newCode :=
    (caiFuFourPairLabelStepProgram (caiFuFourRotateTwo source)
      (caps.cap false) (caps.cap false)).comp oldCode
  let raw := appended.fanout newCode
  let unpack (input : CaiFuFourPowerState caps source × Unit) :=
    (input.1.val, input.2)
  let f (input : CaiFuFourPowerState caps source × Unit) :=
    caiFuFourPowerStateStep caps source input.1 input.2
  have hin (input : CaiFuFourPowerState caps source × Unit) :
      I.encode (unpack input) =
        (stepInputEncoding (caiFuFourPowerStateEncoding caps source)
          unitBitEncoding).encode input := rfl
  have hout (input : CaiFuFourPowerState caps source × Unit) :
      S.encode (raw.run (unpack input)) =
        (caiFuFourPowerStateEncoding caps source).encode (f input) := by
    rcases input with ⟨state, marker⟩
    change S.encode (state.val.1 ++ [marker],
      (caiFuFourPairLabelStepProgram (caiFuFourRotateTwo source)
        (caps.cap false) (caps.cap false)).run state.val.2) = _
    rfl
  exact {
    run := f
    outputSize := PolynomialOutputSize.transport_encoding
      unpack f hin hout raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      unpack f hin hout raw.polytime }

/-- The four-power state step program computes one state step. -/
@[simp] theorem caiFuFourPowerStateStepProgram_run
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (state : CaiFuFourPowerState caps source) (marker : Unit) :
    (caiFuFourPowerStateStepProgram caps source).run (state, marker) =
      caiFuFourPowerStateStep caps source state marker := rfl

end

end SymPlGH.Bridge
