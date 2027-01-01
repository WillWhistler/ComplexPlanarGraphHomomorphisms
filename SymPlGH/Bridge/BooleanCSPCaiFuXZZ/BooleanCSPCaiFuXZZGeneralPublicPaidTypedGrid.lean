module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicTypedProgram
public import SymPlGH.Bridge.XZZPaidCapMarkerGrid
public import SymPlGH.Bridge.XZZCapGridFlattenOrder
public import SymPlGH.Bridge.XZZSourcePaidPhysicalReadoutProgram
public import PlanarHom.LocalListRecode

/-!
# Source-paid typed XZZ query grid for arbitrary plane graphs

The original public plane graph supplies its ordered edge frames. Those
frames pay for every cap marker in the row-major interpolation grid; the
general public printer then produces typed cubic bipartite queries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open SymPlGH.XZZ


abbrev N_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid := BitEncoding.nat
abbrev BooleanCSPCaiFuXZZGeneralPublicPaidTypedGrid.SourceEdge := N_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid.prod (N_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid.prod N_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid)
open BooleanCSPCaiFuXZZGeneralPublicPaidTypedGrid
abbrev BooleanCSPCaiFuXZZGeneralPublicPaidTypedGrid.Triple := SourceEdge.toFinEncoding
abbrev TripleList := SymPlGH.listBitEncoding Triple
noncomputable abbrev Source_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid := publicInputBits.toFinEncoding
abbrev Markers_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid :=
  SymPlGH.listBitEncoding SymPlGH.unitBitEncoding
abbrev BooleanCSPCaiFuXZZGeneralPublicPaidTypedGrid.Caps := SymPlGH.prodBitEncoding Markers_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid Markers_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid
abbrev CapGrid := SymPlGH.listBitEncoding Caps
noncomputable abbrev QueryList :=
  SymPlGH.listBitEncoding
    caiFuXZZCubicBipartitePlaneSourceBitEncoding

/-- Extract every ordered edge occurrence of an arbitrary public plane
source through the checked public-to-mixed conversion. -/
noncomputable def xzzGeneralPublicEdgeFramesProgram :
    Program PlaneGraphInput (List (ℕ × (ℕ × ℕ))) Source_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid TripleList := by
  let base : Program PlaneGraphInput MixedCode Source_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid
      MixedCode.encoding.toFinEncoding :=
    publicMixedCode_fp.toLocalProgram
      MixedCode.encoding.toFinEncoding (by intro _; rfl)
  let edges : Program MixedCode (List (ℕ × (ℕ × ℕ)))
      MixedCode.encoding.toFinEncoding
      SourceEdge.list.toFinEncoding :=
    MixedCode.fp_edges.toLocalProgram
      SourceEdge.list.toFinEncoding (by intro _; rfl)
  exact ((PlanarHom.LocalListRecode.localProgram SourceEdge).comp
    edges).comp base

/-- The edge frames program computes the edge frames of a plane graph input. -/
@[simp] theorem xzzGeneralPublicEdgeFramesProgram_run
    (input : PlaneGraphInput) :
    xzzGeneralPublicEdgeFramesProgram.run input =
      input.val.toPlanarHomMixedCode.edges := by
  have h := FP.toLocalProgram_run SourceEdge.list.toFinEncoding
    MixedCode.fp_edges (fun _ => rfl)
      input.val.toPlanarHomMixedCode
  have hbase := FP.toLocalProgram_run
    MixedCode.encoding.toFinEncoding publicMixedCode_fp
    (fun _ => rfl) input
  simpa [xzzGeneralPublicEdgeFramesProgram, hbase] using h

/-- One paid frame per source edge determines the full cap-marker grid. -/
noncomputable def xzzGeneralPublicCapMarkerGridProgram :
    Program PlaneGraphInput (List (List Unit × List Unit))
      Source_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid CapGrid :=
  (xzzCapMarkerGridFromEdgeFramesProgram Triple).comp
    xzzGeneralPublicEdgeFramesProgram

/-- The cap marker grid program computes the grid from the edge frames. -/
@[simp] theorem xzzGeneralPublicCapMarkerGridProgram_run
    (input : PlaneGraphInput) :
    xzzGeneralPublicCapMarkerGridProgram.run input =
      (xzzCapMarkerGridFromEdgeFramesProgram Triple).run
        input.val.toPlanarHomMixedCode.edges := by
  simp [xzzGeneralPublicCapMarkerGridProgram]

/-- The complete public-source-paid grid of typed cubic bipartite
XZZ oracle queries. -/
noncomputable def caiFuXZZGeneralPublicPaidTypedGridProgram
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity) :
    Program PlaneGraphInput
      (List CaiFuXZZCubicBipartitePlaneSource) Source_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid QueryList :=
  (caiFuXZZGeneralPublicTypedGridProgram hhost).comp
    ((Program.identity Source_booleanCSPCaiFuXZZGeneralPublicPaidTypedGrid).fanout
      xzzGeneralPublicCapMarkerGridProgram)

/-- The typed grid program computes the public typed grid. -/
@[simp] theorem caiFuXZZGeneralPublicPaidTypedGridProgram_run
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity)
    (input : PlaneGraphInput) :
    (caiFuXZZGeneralPublicPaidTypedGridProgram hhost).run input =
      (caiFuXZZGeneralPublicTypedGridProgram hhost).run
        (input, xzzGeneralPublicCapMarkerGridProgram.run input) := by
  simp only [caiFuXZZGeneralPublicPaidTypedGridProgram,
    Program.comp_run, Program.fanout_run, Program.identity_run]

/-- The typed oracle values are exactly the complete physical Fig. 3
answer vector in the paid rational interpolation order, for an
arbitrary original plane graph. -/
theorem caiFuXZZGeneralPublicPaidTypedGridProgram_values
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity)
    (input : PlaneGraphInput) :
    ((caiFuXZZGeneralPublicPaidTypedGridProgram hhost).run
      input).map caiFuXZZPublicVertexCoverValue =
        xzzExplicitGraphAnswers (caiFuXZZGeneralPublicDirectRows input) := by
  rw [caiFuXZZGeneralPublicPaidTypedGridProgram_run,
    caiFuXZZGeneralPublicTypedGridProgram_values,
    xzzGeneralPublicCapMarkerGridProgram_run,
    xzzCapMarkerGridFromEdgeFramesProgram_eq_paidCapGrid,
    List.map_map]
  simp only [Function.comp_def]
  rw [xzzCapGridFromEdgeFramesProgram_flattened]
  unfold xzzExplicitGraphAnswers
  conv_rhs => rw [Fintype.card_fin]
  rw [List.map_ofFn]
  let answer : ℕ → ℕ → ℚ := fun cycle cross =>
    (Nat.card {selected // XzzGraphCover
      (xzzFig3ReplacedGraph (caiFuXZZGeneralPublicDirectRows input)
        cycle cross) selected} : ℚ)
  let rows := (XZZ.explicitDegreeThreeIndices
    (4 * input.val.toPlanarHomMixedCode.edges.length)).length
  let cols := (XZZ.explicitDegreeThreeIndices
    (2 * input.val.toPlanarHomMixedCode.edges.length)).length
  change List.ofFn (fun row : Fin (rows * cols) =>
      answer (List.replicate (finProdFinEquiv.symm row).1.val ()).length
        (List.replicate (finProdFinEquiv.symm row).2.val ()).length) =
    List.ofFn (fun row : Fin (rows * cols) =>
      answer (finProdFinEquiv.symm row).1.val
        (finProdFinEquiv.symm row).2.val)
  apply List.ofFn_inj.mpr
  funext row
  simp only [List.length_replicate]

/-- The interpolation metadata depends only on the number of source
edge frames. Thus a public source's numeric edge frames may pay for
the readout even though its typed edge set is a finite index type. -/
theorem xzzSourcePaidPhysicalReadoutProgram_sourceCovers_fromFrames
    {V E Edge : Type} [Fintype V] [Fintype E]
    [DecidableEq E] [DecidableEq (Dart E)]
    {G : PlanarHom.MultiGraph V E}
    (edgeEncoding : BitEncoding Edge)
    (edges : List Edge)
    (hedges : edges.length = Fintype.card E)
    (R : RotationRows G)
    (hincident : ∀ v : V, ∃ a : Dart E,
      (G.dartPair a).1 = v) :
    (xzzSourcePaidPhysicalReadoutProgram edgeEncoding).run
      (edges, xzzExplicitGraphAnswers R) =
        (Nat.card {cover : Finset V // ∀ e : E,
          G.src e ∈ cover ∨ G.dst e ∈ cover} : ℚ) := by
  rw [xzzSourcePaidPhysicalReadoutProgram_run,
    xzzInterpolationMetadataFromEdgeFramesProgram_explicit,
    hedges]
  change xzzPhysicalSelectedCoefficientSumProgram.run
    ((explicitSelectedCoefficientIndices
      (4 * Fintype.card E) (2 * Fintype.card E)).map Fin.val,
      xzzExplicitPhysicalQueryData R) = _
  exact xzzExplicitPhysicalSelectedSumProgram_eq_sourceCovers
    R hincident

/-- Feeding the complete source-paid typed oracle answer list to the
paid rational readout returns the original cover count, provided each
original vertex is incident to an edge. The active-source compiler
discharges this premise after deleting isolated vertices. -/
theorem caiFuXZZGeneralPublicPaidTypedGridProgram_readout
    (hhost : CaiFuXZZGeneralPublicComputedHostPlanarity)
    (input : PlaneGraphInput)
    (hincident : ∀ v : Fin input.val.vertices,
      ∃ a : Dart (Fin input.val.toPlanarHomMixedCode.edges.length),
        ((input.val.toPlanarHomMixedCode.toMultiGraph
          input.to_planar_hom_mixed_planar_valid.1).dartPair a).1 = v) :
    (xzzSourcePaidPhysicalReadoutProgram Triple).run
      (input.val.toPlanarHomMixedCode.edges,
        ((caiFuXZZGeneralPublicPaidTypedGridProgram hhost).run
          input).map caiFuXZZPublicVertexCoverValue) =
      (Nat.card {cover : Finset (Fin input.val.vertices) //
        ∀ e : Fin input.val.toPlanarHomMixedCode.edges.length,
          (input.val.toPlanarHomMixedCode.toMultiGraph
            input.to_planar_hom_mixed_planar_valid.1).src e ∈ cover ∨
          (input.val.toPlanarHomMixedCode.toMultiGraph
            input.to_planar_hom_mixed_planar_valid.1).dst e ∈ cover} : ℚ) := by
  rw [caiFuXZZGeneralPublicPaidTypedGridProgram_values]
  exact xzzSourcePaidPhysicalReadoutProgram_sourceCovers_fromFrames
    Triple input.val.toPlanarHomMixedCode.edges
    (by simp) (caiFuXZZGeneralPublicDirectRows input) hincident

end SymPlGH.Bridge
