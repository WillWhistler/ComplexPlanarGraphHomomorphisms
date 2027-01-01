module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZReplacementNumericExact
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZReplacementGraphGridProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZOrderedPublicQuery

/-! The source-paid public XZZ graph words are the exact typed physical
query codes, including their ordered cross and cycle edge occurrences. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Complexity
open PlanarCounting.Statement

private theorem xzzPublicRotation_eq_typed
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    (caiFuXZZPublicRotationTablesProgram.run input).1 =
      xzzTypedRotationTable (caiFuXZZPublicDirectRows input) := by
  simpa only [xzzTypedRotationTable] using
    caiFuXZZPublicRotationTablesProgram_rotationEntry input

/-- For any marker-supplied cap pair, the paid public graph word equals
the ordered finite graph code of the physical replacement construction.
No drawing premise is needed for this code equality. -/
theorem caiFuXZZPublicReplacementGraphProgram_typed
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (cycleMarkers crossMarkers : List Unit) :
    caiFuXZZPublicReplacementGraphProgram.run
      (input, (cycleMarkers, crossMarkers)) =
      GraphCode.ofPlanarHomCode
        (xzzFig3ReplacementOrderedGraphCode
          (finCongr
            (Fintype.card_fin
              input.val.val.toPlanarHomMixedCode.edges.length).symm)
          (caiFuXZZPublicDirectRows input)
          cycleMarkers.length crossMarkers.length) := by
  rw [caiFuXZZPublicReplacementGraphProgram_exact,
    xzzPublicRotation_eq_typed]
  exact congrArg GraphCode.ofPlanarHomCode
    (xzzFig3NumericReplacementCode_typed
      (caiFuXZZPublicDirectRows input)
      cycleMarkers.length crossMarkers.length)

/-- Under the explicit doubled-host planarity premise, the paid word
is literally the public typed query value's underlying source code. -/
theorem caiFuXZZPublicReplacementGraphProgram_queryCode
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (cycleMarkers crossMarkers : List Unit)
    (hhost : (caiFuXZZDoublePolygon
      (caiFuXZZPublicDirectRows input)).Planar) :
    caiFuXZZPublicReplacementGraphProgram.run
      (input, (cycleMarkers, crossMarkers)) =
      (xzzFig3OrderedReplacementPublicCubicQuery
        (finCongr
          (Fintype.card_fin
            input.val.val.toPlanarHomMixedCode.edges.length).symm)
        (caiFuXZZPublicDirectRows input)
        cycleMarkers.length crossMarkers.length hhost).val.val := by
  exact caiFuXZZPublicReplacementGraphProgram_typed
    input cycleMarkers crossMarkers

end SymPlGH.Bridge
