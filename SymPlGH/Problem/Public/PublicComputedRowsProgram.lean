module

public import SymPlGH.Problem.Twin.TwinSplitThreeLabelPrintedAllInput
public import SymPlGH.Problem.ComputedRotationPlane
public import SymPlGH.Problem.Planar.PlanarHomInputWriter
public import PlanarHom.PlanarityLRConstraintMachines
public import PlanarHom.FisherExpansionMachines

/-!
# Source-paid computed incidence rows for public GH graphs

The copied aligned-LR machinery emits a complete ordered dart row at each
vertex. This module composes its standard TM2 program with the public GH
graph writer and the source-paid active-input printer. The rows retain the
two edge ends of a loop as separate occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The literal Fisher endpoint rows computed from a public plane graph. -/
def publicComputedRows (input : PlaneGraphInput) :
    PlanarHom.FisherContourOrder.Rows :=
  PlanarHom.FisherContourOrder.computedRows
    input.val.toPlanarHomMixedCode

/-- The public graph word is compiled to the one-label mixed code with a
standard polynomial-time TM2, including the bitized input alphabet. -/
theorem publicPlaneGraph_to_mixed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.toFinEncoding.encode
      MixedCode.encoding.encode
      (fun input : PlaneGraphInput =>
        input.val.toPlanarHomMixedCode)) := by
  have hdecode :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective
  have hgraph : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput MixedCode.encoding.encode
      (fun input : PlaneGraphInput =>
        input.val.toPlanarHomMixedCode)) := by
    obtain ⟨machine⟩ :=
      PlaneGraphInput.toPlanarHomMixedInput_polytime
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro input
    simpa only [PlaneGraphInput.toPlanarHomMixedInput,
      PlanarHom.Complexity.BitEncoding.restrict] using machine.outputsFun input
  have h := TM2OutputSize.comp_polytime_witnesses
    ⟨hdecode⟩ hgraph
  simpa only [publicInputBits, BitEncoding.ofLocal,
    BitEncoding.toFinEncoding, Function.comp_def,
    encodePlaneGraphInput, id_eq] using h

/-- The complete computed incidence-row word is physically emitted in
polynomial time from the public plane-graph word. -/
theorem publicComputedRows_polytime :
    PolytimeComputable publicInputBits.toFinEncoding
      PlanarHom.FisherCodeMachines.rowsCode.toFinEncoding
      publicComputedRows := by
  have hrows : Nonempty (Turing.TM2ComputableInPolyTime
      MixedCode.encoding.encode
      PlanarHom.FisherCodeMachines.rowsCode.encode
      PlanarHom.FisherContourOrder.computedRows) := by
    exact PlanarHom.FisherContourOrder.fp_computedRows
  have h := TM2OutputSize.comp_polytime_witnesses
    publicPlaneGraph_to_mixed_polytime hrows
  change Nonempty (Turing.TM2ComputableInPolyTime
    publicInputBits.toFinEncoding.encode
    PlanarHom.FisherCodeMachines.rowsCode.toFinEncoding.encode
    (fun input : PlaneGraphInput =>
      PlanarHom.FisherContourOrder.computedRows
        input.val.toPlanarHomMixedCode))
  simpa only [BitEncoding.toFinEncoding, Function.comp_def] using h

/-- A standard TM2 program for the exact ordered row list. -/
noncomputable def publicComputedRowsProgram :
    Program PlaneGraphInput PlanarHom.FisherContourOrder.Rows
      publicInputBits.toFinEncoding
      PlanarHom.FisherCodeMachines.rowsCode.toFinEncoding :=
  Program.ofPolytime _ _ publicComputedRows
    publicComputedRows_polytime

/-- The computed rows program returns the public computed rows of the input. -/
@[simp] theorem publicComputedRowsProgram_run
    (input : PlaneGraphInput) :
    publicComputedRowsProgram.run input =
      publicComputedRows input := rfl

/-- The same writer after source-paid removal of isolated vertices. -/
noncomputable def publicActiveComputedRowsProgram :
    Program PlaneGraphInput PlanarHom.FisherContourOrder.Rows
      publicInputBits.toFinEncoding
      PlanarHom.FisherCodeMachines.rowsCode.toFinEncoding :=
  publicComputedRowsProgram.comp publicPrintedActivePlaneInputProgram

/-- The active computed rows program returns the computed rows of the printed active plane input. -/
@[simp] theorem publicActiveComputedRowsProgram_run
    (input : PlaneGraphInput) :
    publicActiveComputedRowsProgram.run input =
      PlanarHom.FisherContourOrder.computedRows
        (publicPrintedActivePlaneInput input).val.toPlanarHomMixedCode := by
  simp [publicActiveComputedRowsProgram, publicComputedRows]

end SymPlGH.GHStatement
