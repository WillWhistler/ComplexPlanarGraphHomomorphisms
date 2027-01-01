module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicRotation
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPublicReplacementTypedProgram

/-! Public XZZ replacement query words from an arbitrary original
planar graph. The resulting graph is cubic even if the input is not. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open PlanarCounting.Statement
open SymPlGH.GHStatement

abbrev N_booleanCSPCaiFuXZZGeneralPublicReplacementProgram := SymPlGH.natBitEncoding
abbrev BooleanCSPCaiFuXZZGeneralPublicReplacementProgram.NL := SymPlGH.listBitEncoding N_booleanCSPCaiFuXZZGeneralPublicReplacementProgram
open BooleanCSPCaiFuXZZGeneralPublicReplacementProgram
abbrev Markers_booleanCSPCaiFuXZZGeneralPublicReplacementProgram :=
  SymPlGH.listBitEncoding SymPlGH.unitBitEncoding
abbrev BooleanCSPCaiFuXZZGeneralPublicReplacementProgram.Caps := SymPlGH.prodBitEncoding Markers_booleanCSPCaiFuXZZGeneralPublicReplacementProgram Markers_booleanCSPCaiFuXZZGeneralPublicReplacementProgram
noncomputable abbrev BooleanCSPCaiFuXZZGeneralPublicReplacementProgram.SourceInput := SymPlGH.prodBitEncoding
  publicInputBits.toFinEncoding Caps

/-- The degree-unrestricted public plane word supplies its exact paid
rotation table to the numeric block-fold printer. -/
noncomputable def caiFuXZZGeneralPublicReplacementNumericProgram :
    Program (PlaneGraphInput × (List Unit × List Unit))
      PlanarHom.Complexity.GraphCode SourceInput
      xzzCapNumericGraphEncoding := by
  let source := projectFirst publicInputBits.toFinEncoding Caps
  let caps := projectSecond publicInputBits.toFinEncoding Caps
  let rotation := (projectFirst NL NL).comp
    (caiFuXZZGeneralPublicRotationTablesProgram.comp source)
  exact xzzFig3NumericReplacementCodeProgram.comp
    (rotation.fanout caps)

/-- The replacement program computes the numeric replacement code. -/
@[simp] theorem caiFuXZZGeneralPublicReplacementNumericProgram_run
    (input : PlaneGraphInput)
    (cycleMarkers crossMarkers : List Unit) :
    caiFuXZZGeneralPublicReplacementNumericProgram.run
      (input, (cycleMarkers, crossMarkers)) =
      xzzFig3NumericReplacementCode
        (caiFuXZZGeneralPublicRotationTablesProgram.run input).1
        cycleMarkers.length crossMarkers.length := by
  simp [caiFuXZZGeneralPublicReplacementNumericProgram]

/-- Source-paid public graph word, with the same ordered edge list as
the physical XZZ replacement graph. -/
noncomputable def caiFuXZZGeneralPublicReplacementGraphProgram :
    Program (PlaneGraphInput × (List Unit × List Unit))
      GraphCode SourceInput publicGraphBits :=
  xzzNumericGraphToPublicProgram.comp
    caiFuXZZGeneralPublicReplacementNumericProgram

/-- The general replacement graph program returns the public graph code of the ordered replacement
    graph code, with as many cycle steps and cross steps as there are markers of each kind. -/
theorem caiFuXZZGeneralPublicReplacementGraphProgram_typed
    (input : PlaneGraphInput)
    (cycleMarkers crossMarkers : List Unit) :
    caiFuXZZGeneralPublicReplacementGraphProgram.run
      (input, (cycleMarkers, crossMarkers)) =
      GraphCode.ofPlanarHomCode
        (xzzFig3ReplacementOrderedGraphCode
          (finCongr (Fintype.card_fin
            input.val.toPlanarHomMixedCode.edges.length).symm)
          (caiFuXZZGeneralPublicDirectRows input)
          cycleMarkers.length crossMarkers.length) := by
  change GraphCode.ofPlanarHomCode
      (caiFuXZZGeneralPublicReplacementNumericProgram.run
        (input, (cycleMarkers, crossMarkers))) = _
  rw [caiFuXZZGeneralPublicReplacementNumericProgram_run,
    caiFuXZZGeneralPublicRotationTablesProgram_rotationEntry]
  exact congrArg GraphCode.ofPlanarHomCode
    (xzzFig3NumericReplacementCode_typed
      (caiFuXZZGeneralPublicDirectRows input)
      cycleMarkers.length crossMarkers.length)

/-- Exact drawing obligation for the computed source LR
rows, with arbitrary original vertex degrees. The geometric cycle
patch is a separate theorem. -/
def CaiFuXZZGeneralPublicComputedHostPlanarity : Prop :=
  ∀ input : PlaneGraphInput,
    (caiFuXZZDoublePolygon
      (caiFuXZZGeneralPublicDirectRows input)).Planar

end SymPlGH.Bridge
