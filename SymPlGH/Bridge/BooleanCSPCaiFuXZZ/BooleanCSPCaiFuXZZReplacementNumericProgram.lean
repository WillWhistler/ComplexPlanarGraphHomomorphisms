module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZBlockNumericFoldProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZNumericGraphRecode

/-! A paid complete XZZ graph query printer from public LR rotation
rows and physical unit-marker cap lengths. The host and both capped
blocks are printed by earlier standard-TM2 programs; the final fold
keeps the exact cross-before-cycle occurrence order. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuXZZReplacementNumericProgram := SymPlGH.natBitEncoding
abbrev BooleanCSPCaiFuXZZReplacementNumericProgram.NL := SymPlGH.listBitEncoding N_booleanCSPCaiFuXZZReplacementNumericProgram
open BooleanCSPCaiFuXZZReplacementNumericProgram
abbrev Markers_booleanCSPCaiFuXZZReplacementNumericProgram := SymPlGH.listBitEncoding SymPlGH.unitBitEncoding
abbrev BooleanCSPCaiFuXZZReplacementNumericProgram.Caps := SymPlGH.prodBitEncoding Markers_booleanCSPCaiFuXZZReplacementNumericProgram Markers_booleanCSPCaiFuXZZReplacementNumericProgram
abbrev BooleanCSPCaiFuXZZReplacementNumericProgram.QueryInput := SymPlGH.prodBitEncoding NL Caps
noncomputable abbrev BooleanCSPCaiFuXZZReplacementNumericProgram.SourceInput := SymPlGH.prodBitEncoding
  caiFuXZZCubicBipartitePlaneSourceBitEncoding Caps

/-- The exact full replacement graph is printed from the host rotation
table and the two unit-marker lists. The first marker list is the
cycle-cap length and the second is the cross-cap length. -/
noncomputable def xzzFig3NumericReplacementCodeProgram :
    Program (List ℕ × (List Unit × List Unit)) PlanarHom.Complexity.GraphCode
      QueryInput xzzCapNumericGraphEncoding := by
  let rotation := projectFirst NL Caps
  let caps := projectSecond NL Caps
  let cycleMarkers := (projectFirst Markers_booleanCSPCaiFuXZZReplacementNumericProgram Markers_booleanCSPCaiFuXZZReplacementNumericProgram).comp caps
  let crossMarkers := (projectSecond Markers_booleanCSPCaiFuXZZReplacementNumericProgram Markers_booleanCSPCaiFuXZZReplacementNumericProgram).comp caps
  let host := xzzDoublePolygonNumericCodeProgram.comp rotation
  let cross := xzzFig3SBlockNumericCodeProgram.comp crossMarkers
  let cycle := xzzFig3SBlockNumericCodeProgram.comp cycleMarkers
  let crossCount := (framedListLengthUnary N_booleanCSPCaiFuXZZReplacementNumericProgram).comp rotation
  exact xzzTwoBlockNumericCodeProgram.comp
    (host.fanout (cross.fanout (cycle.fanout crossCount)))

/-- The numeric replacement program computes the numeric replacement code. -/
@[simp] theorem xzzFig3NumericReplacementCodeProgram_run
    (rotation : List ℕ) (cycleMarkers crossMarkers : List Unit) :
    xzzFig3NumericReplacementCodeProgram.run
      (rotation, (cycleMarkers, crossMarkers)) =
      xzzFig3NumericReplacementCode rotation
        cycleMarkers.length crossMarkers.length := by
  simp [xzzFig3NumericReplacementCodeProgram,
    xzzFig3NumericReplacementCode,
    xzzFig3SBlockNumericCodeProgram_run]

/-- The endpoint-only public cubic source supplies its exact paid
rotation table to the complete numeric replacement printer. -/
noncomputable def caiFuXZZPublicReplacementNumericProgram :
    Program
      (CaiFuXZZCubicBipartitePlaneSource × (List Unit × List Unit))
      PlanarHom.Complexity.GraphCode SourceInput
      xzzCapNumericGraphEncoding := by
  let source := projectFirst
    caiFuXZZCubicBipartitePlaneSourceBitEncoding Caps
  let caps := projectSecond
    caiFuXZZCubicBipartitePlaneSourceBitEncoding Caps
  let rotation := (projectFirst NL NL).comp
    (caiFuXZZPublicRotationTablesProgram.comp source)
  exact xzzFig3NumericReplacementCodeProgram.comp
    (rotation.fanout caps)

/-- The public replacement program computes the numeric replacement code of the input. -/
@[simp] theorem caiFuXZZPublicReplacementNumericProgram_run
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (cycleMarkers crossMarkers : List Unit) :
    caiFuXZZPublicReplacementNumericProgram.run
      (input, (cycleMarkers, crossMarkers)) =
      xzzFig3NumericReplacementCode
        (caiFuXZZPublicRotationTablesProgram.run input).1
        cycleMarkers.length crossMarkers.length := by
  simp [caiFuXZZPublicReplacementNumericProgram]

/-- The complete output is an ordinary public graph word. This is
the exact graph-code query; its planar promise still requires the
separate doubled-host drawing and replacement geometry. -/
noncomputable def caiFuXZZPublicReplacementGraphProgram :
    Program
      (CaiFuXZZCubicBipartitePlaneSource × (List Unit × List Unit))
      PlanarCounting.Statement.GraphCode SourceInput
      PlanarCounting.Statement.publicGraphBits :=
  xzzNumericGraphToPublicProgram.comp
    caiFuXZZPublicReplacementNumericProgram

/-- The replacement graph program writes the numeric replacement code. -/
theorem caiFuXZZPublicReplacementGraphProgram_exact
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (cycleMarkers crossMarkers : List Unit) :
    caiFuXZZPublicReplacementGraphProgram.run
      (input, (cycleMarkers, crossMarkers)) =
      PlanarCounting.Statement.GraphCode.ofPlanarHomCode
        (xzzFig3NumericReplacementCode
          (caiFuXZZPublicRotationTablesProgram.run input).1
          cycleMarkers.length crossMarkers.length) := by
  simp [caiFuXZZPublicReplacementGraphProgram]

end SymPlGH.Bridge
