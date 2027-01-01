module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPublicReplacementTypedPrinter
public import SymPlGH.Complexity.Structured.OfPolytime
public import PlanarHom.LocalProgramBridge
public import PlanarHom.MachineOutputTransport

/-! Proof-erased certification of the paid public XZZ graph-word printer
as a program returning actual planar cubic bipartite query sources. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarCounting.Statement
open PlanarHom.Complexity

abbrev Markers_booleanCSPCaiFuXZZPublicReplacementTypedProgram :=
  SymPlGH.listBitEncoding SymPlGH.unitBitEncoding
abbrev BooleanCSPCaiFuXZZPublicReplacementTypedProgram.Caps := SymPlGH.prodBitEncoding Markers_booleanCSPCaiFuXZZPublicReplacementTypedProgram Markers_booleanCSPCaiFuXZZPublicReplacementTypedProgram
open BooleanCSPCaiFuXZZPublicReplacementTypedProgram
noncomputable abbrev BooleanCSPCaiFuXZZPublicReplacementTypedProgram.SourceInput := SymPlGH.prodBitEncoding
  caiFuXZZCubicBipartitePlaneSourceBitEncoding Caps

/-- The exact typed query underlying the paid replacement word. -/
noncomputable def caiFuXZZPublicReplacementTypedQuery
    (hhost : CaiFuXZZPublicComputedHostPlanarity)
    (packet : CaiFuXZZCubicBipartitePlaneSource ×
      (List Unit × List Unit)) : CaiFuXZZCubicBipartitePlaneSource :=
  xzzFig3OrderedReplacementPublicCubicQuery
    (finCongr (Fintype.card_fin
      packet.1.val.val.toPlanarHomMixedCode.edges.length).symm)
    (caiFuXZZPublicDirectRows packet.1)
    packet.2.1.length packet.2.2.length (hhost packet.1)

theorem caiFuXZZPublicReplacementTypedQuery_sameWords
    (hhost : CaiFuXZZPublicComputedHostPlanarity)
    (packet : CaiFuXZZCubicBipartitePlaneSource ×
      (List Unit × List Unit)) :
    PlanarCounting.Statement.publicGraphBits.encode
      (caiFuXZZPublicReplacementGraphProgram.run packet) =
    caiFuXZZCubicBipartitePlaneSourceBitEncoding.encode
      (caiFuXZZPublicReplacementTypedQuery hhost packet) := by
  have hcode := caiFuXZZPublicReplacementGraphProgram_queryCode
    packet.1 packet.2.1 packet.2.2 (hhost packet.1)
  rw [hcode]
  rfl

/-- The public graph printer's unchanged TM2 is a polynomial-time
printer of fully certified planar cubic bipartite XZZ queries. The
host-planarity premise is kept explicit. -/
noncomputable def caiFuXZZPublicReplacementTypedQueryProgram
    (hhost : CaiFuXZZPublicComputedHostPlanarity) :
    Program
      (CaiFuXZZCubicBipartitePlaneSource ×
        (List Unit × List Unit))
      CaiFuXZZCubicBipartitePlaneSource SourceInput
      caiFuXZZCubicBipartitePlaneSourceBitEncoding := by
  let raw := caiFuXZZPublicReplacementGraphProgram
  have hfp : FP (BitEncoding.ofLocal SourceInput)
      (BitEncoding.ofLocal caiFuXZZCubicBipartitePlaneSourceBitEncoding)
      (caiFuXZZPublicReplacementTypedQuery hhost) :=
    (FP.ofLocalProgram raw).transportOutput (by
      intro packet
      exact caiFuXZZPublicReplacementTypedQuery_sameWords hhost packet)
  exact hfp.toLocalProgram
    caiFuXZZCubicBipartitePlaneSourceBitEncoding (by intro _; rfl)

/-- The replacement typed query program computes the typed replacement query of a packet. -/
@[simp] theorem caiFuXZZPublicReplacementTypedQueryProgram_run
    (hhost : CaiFuXZZPublicComputedHostPlanarity)
    (packet : CaiFuXZZCubicBipartitePlaneSource ×
      (List Unit × List Unit)) :
    (caiFuXZZPublicReplacementTypedQueryProgram hhost).run packet =
      caiFuXZZPublicReplacementTypedQuery hhost packet := rfl

/-- Source-paid row-major typed oracle queries from any already framed
marker grid. The list machine retains the same source word and applies
the certified one-query printer to each cap pair in order. -/
noncomputable def caiFuXZZPublicReplacementTypedGridProgram
    (hhost : CaiFuXZZPublicComputedHostPlanarity) :
    Program
      (CaiFuXZZCubicBipartitePlaneSource ×
        List (List Unit × List Unit))
      (List CaiFuXZZCubicBipartitePlaneSource)
      (SymPlGH.prodBitEncoding
        caiFuXZZCubicBipartitePlaneSourceBitEncoding
        (SymPlGH.listBitEncoding Caps))
      (SymPlGH.listBitEncoding
        caiFuXZZCubicBipartitePlaneSourceBitEncoding) :=
  retainedWordRow (caiFuXZZPublicReplacementTypedQueryProgram hhost)

/-- The replacement typed grid program computes the typed replacement query for each cap pair. -/
@[simp] theorem caiFuXZZPublicReplacementTypedGridProgram_run
    (hhost : CaiFuXZZPublicComputedHostPlanarity)
    (input : CaiFuXZZCubicBipartitePlaneSource)
    (grid : List (List Unit × List Unit)) :
    (caiFuXZZPublicReplacementTypedGridProgram hhost).run (input, grid) =
      grid.map fun caps =>
        caiFuXZZPublicReplacementTypedQuery hhost (input, caps) := by
  simp only [caiFuXZZPublicReplacementTypedGridProgram,
    retainedWordRow_run,
    caiFuXZZPublicReplacementTypedQueryProgram_run]

end SymPlGH.Bridge
