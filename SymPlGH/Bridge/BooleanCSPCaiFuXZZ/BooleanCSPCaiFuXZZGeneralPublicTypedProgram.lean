module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicReplacementProgram

/-! Proof-erased typed XZZ query compiler from a degree-unrestricted
public plane source. This is the source shape used in Xia–Zhang–Zhao §3.1
reduction from planar bipartite vertex covers. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity

abbrev Markers_booleanCSPCaiFuXZZGeneralPublicTypedProgram :=
  SymPlGH.listBitEncoding SymPlGH.unitBitEncoding
abbrev BooleanCSPCaiFuXZZGeneralPublicTypedProgram.Caps := SymPlGH.prodBitEncoding Markers_booleanCSPCaiFuXZZGeneralPublicTypedProgram Markers_booleanCSPCaiFuXZZGeneralPublicTypedProgram
open BooleanCSPCaiFuXZZGeneralPublicTypedProgram
noncomputable abbrev BooleanCSPCaiFuXZZGeneralPublicTypedProgram.SourceInput := SymPlGH.prodBitEncoding
  publicInputBits.toFinEncoding Caps

/-- The typed cubic bipartite query constructed from an arbitrary
public plane source graph. -/
noncomputable def caiFuXZZGeneralPublicTypedQuery
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity)
    (packet : PlaneGraphInput × (List Unit × List Unit)) :
    CaiFuXZZCubicBipartitePlaneSource :=
  xzzFig3OrderedReplacementPublicCubicQuery
    (finCongr (Fintype.card_fin
      packet.1.val.toPlanarHomMixedCode.edges.length).symm)
    (caiFuXZZGeneralPublicDirectRows packet.1)
    packet.2.1.length packet.2.2.length (hhost packet.1)

theorem caiFuXZZGeneralPublicTypedQuery_sameWords
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity)
    (packet : PlaneGraphInput × (List Unit × List Unit)) :
    publicGraphBits.encode
      (caiFuXZZGeneralPublicReplacementGraphProgram.run packet) =
    caiFuXZZCubicBipartitePlaneSourceBitEncoding.encode
      (caiFuXZZGeneralPublicTypedQuery hhost packet) := by
  rw [caiFuXZZGeneralPublicReplacementGraphProgram_typed]
  rfl

/-- Under the explicit computed-host planarity premise, the exact
degree-unrestricted public word printer is a paid typed cubic query
program. Its source is an arbitrary planar graph word. -/
noncomputable def caiFuXZZGeneralPublicTypedQueryProgram
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity) :
    Program (PlaneGraphInput × (List Unit × List Unit))
      CaiFuXZZCubicBipartitePlaneSource SourceInput
      caiFuXZZCubicBipartitePlaneSourceBitEncoding := by
  let raw := caiFuXZZGeneralPublicReplacementGraphProgram
  have hfp : FP (BitEncoding.ofLocal SourceInput)
      (BitEncoding.ofLocal caiFuXZZCubicBipartitePlaneSourceBitEncoding)
      (caiFuXZZGeneralPublicTypedQuery hhost) :=
    (FP.ofLocalProgram raw).transportOutput (by
      intro packet
      exact caiFuXZZGeneralPublicTypedQuery_sameWords hhost packet)
  exact hfp.toLocalProgram
    caiFuXZZCubicBipartitePlaneSourceBitEncoding (by intro _; rfl)

/-- The typed query program computes the typed query of a packet. -/
@[simp] theorem caiFuXZZGeneralPublicTypedQueryProgram_run
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity)
    (packet : PlaneGraphInput × (List Unit × List Unit)) :
    (caiFuXZZGeneralPublicTypedQueryProgram hhost).run packet =
      caiFuXZZGeneralPublicTypedQuery hhost packet := rfl

/-- The complete ordered query grid is printed by the same retained
source-word TM2 map used in the cubic-only development. -/
noncomputable def caiFuXZZGeneralPublicTypedGridProgram
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity) :
    Program
      (PlaneGraphInput × List (List Unit × List Unit))
      (List CaiFuXZZCubicBipartitePlaneSource)
      (SymPlGH.prodBitEncoding publicInputBits.toFinEncoding
        (SymPlGH.listBitEncoding Caps))
      (SymPlGH.listBitEncoding
        caiFuXZZCubicBipartitePlaneSourceBitEncoding) :=
  retainedWordRow (caiFuXZZGeneralPublicTypedQueryProgram hhost)

/-- The typed grid program computes the typed query for each cap pair in the grid. -/
@[simp] theorem caiFuXZZGeneralPublicTypedGridProgram_run
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity)
    (input : PlaneGraphInput)
    (grid : List (List Unit × List Unit)) :
    (caiFuXZZGeneralPublicTypedGridProgram hhost).run (input, grid) =
      grid.map fun caps =>
        caiFuXZZGeneralPublicTypedQuery hhost (input, caps) := by
  simp only [caiFuXZZGeneralPublicTypedGridProgram,
    retainedWordRow_run,
    caiFuXZZGeneralPublicTypedQueryProgram_run]

/-- The ordered oracle answers are precisely the rational cover counts
of the physical Fig. 3 replacement graphs. The source degree is not
assumed cubic. -/
theorem caiFuXZZGeneralPublicTypedGridProgram_values
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity)
    (input : PlaneGraphInput)
    (grid : List (List Unit × List Unit)) :
    ((caiFuXZZGeneralPublicTypedGridProgram hhost).run
      (input, grid)).map caiFuXZZPublicVertexCoverValue =
      grid.map fun caps =>
        (Nat.card {selected //
          XzzGraphCover
            (xzzFig3ReplacedGraph
              (caiFuXZZGeneralPublicDirectRows input)
              caps.1.length caps.2.length) selected} : ℚ) := by
  rw [caiFuXZZGeneralPublicTypedGridProgram_run]
  simp only [List.map_map, caiFuXZZGeneralPublicTypedQuery,
    Function.comp_def]
  apply List.map_congr_left
  intro caps _
  exact xzzFig3OrderedReplacementPublicCubicQuery_value
    (finCongr (Fintype.card_fin
      input.val.toPlanarHomMixedCode.edges.length).symm)
    (caiFuXZZGeneralPublicDirectRows input)
    caps.1.length caps.2.length (hhost input)

end SymPlGH.Bridge
