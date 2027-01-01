module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGeneralPublicTypedProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPublicGHCodeProgram
public import SymPlGH.Problem.Bipartite.BipartiteColoring

/-!
# Paid active source for the XZZ planar bipartite cover reduction

The paper starts with a planar bipartite graph of unrestricted degree.
Deleting isolated vertices is necessary before replacing a vertex by a
cycle on its incident darts. This module reuses the public active-graph
printer and certifies that its exact output still has a proper shore
assignment. The value correction is treated separately below.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.MultiGraph.Kasteleyn
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix

noncomputable section

/-- The public source class used before the XZZ degree-unrestricted
polygon replacement. This is a proof-erased restriction of the actual
planar graph word. -/
abbrev CaiFuXZZPlanarBipartiteSource :=
  {input : PlaneGraphInput //
    ∃ side : Fin input.val.vertices → Bool,
      SymPlGH.TwoSorted.IsProperSide input side}

/-- The graph class after the paid removal of isolated vertices. -/
abbrev CaiFuXZZPlanarBipartiteActiveSource :=
  {input : CaiFuXZZPlanarBipartiteSource //
    Function.Surjective
      (SymPlGH.GHStatement.endVertex
        (input.val.val.toGraph (Classical.choose input.val.property)))}

/-- The bit encoding of `CaiFuXZZPlanarBipartiteSource`. -/
noncomputable def caiFuXZZPlanarBipartiteSourceBitEncoding :
    SymPlGH.BitEncoding CaiFuXZZPlanarBipartiteSource :=
  SymPlGH.BitEncoding.restrict publicInputBits.toFinEncoding _

/-- The bit encoding of `CaiFuXZZPlanarBipartiteActiveSource`. -/
noncomputable def caiFuXZZPlanarBipartiteActiveSourceBitEncoding :
    SymPlGH.BitEncoding CaiFuXZZPlanarBipartiteActiveSource :=
  SymPlGH.BitEncoding.restrict
    caiFuXZZPlanarBipartiteSourceBitEncoding _

/-- A proper shore assignment on the public graph restricts to the
printed active vertices. The original edge-occurrence order is kept. -/
theorem caiFuXZZ_publicPrintedActive_proper
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hside : SymPlGH.TwoSorted.IsProperSide input side) :
    ∃ activeSide :
        Fin (publicPrintedActivePlaneInput input).val.vertices → Bool,
      SymPlGH.TwoSorted.IsProperSide
        (publicPrintedActivePlaneInput input) activeSide := by
  let activeSide :
      Fin (publicPrintedActivePlaneInput input).val.vertices → Bool :=
    fun vertex =>
      side ((publicActiveVertexEquiv input).symm vertex).1
  refine ⟨activeSide, ?_⟩
  intro edge
  let G := input.val.toGraph (Classical.choose input.property)
  let H := publicPrintedActiveGraph input
  let edgeEquiv := publicPrintedActiveCodeEdgeEquiv input
  obtain ⟨original, rfl⟩ := edgeEquiv.surjective edge
  change activeSide
      (((publicPrintedActiveCode input).toGraph
        (Classical.choose (publicPrintedActivePlaneInput input).property)).src
          (edgeEquiv original)) ≠
    activeSide
      (((publicPrintedActiveCode input).toGraph
        (Classical.choose (publicPrintedActivePlaneInput input).property)).dst
          (edgeEquiv original))
  rw [publicPrintedActiveCode_toGraph,
    publicPrintedActiveGraph_eq_relabel]
  have h := hside ((publicActiveEdgeEquiv input).symm original)
  change side
      ((input.val.toGraph (Classical.choose input.property)).src
        ((publicActiveEdgeEquiv input).symm original)) ≠
    side
      ((input.val.toGraph (Classical.choose input.property)).dst
        ((publicActiveEdgeEquiv input).symm original)) at h
  simpa [activeSide, edgeEquiv, G, MultiGraph.relabel,
    activeGraph] using h

/-- Positive incidence of every public source vertex is the exact
nonempty-dart hypothesis used by the XZZ selected-coefficient
bijection. The public-to-mixed conversion retains every edge end. -/
theorem caiFuXZZ_publicMixed_incident
    (input : PlaneGraphInput)
    (hincident : Function.Surjective
      (SymPlGH.GHStatement.endVertex
        (input.val.toGraph (Classical.choose input.property)))) :
    ∀ vertex : Fin input.val.vertices,
      ∃ dart : Dart (Fin input.val.toPlanarHomMixedCode.edges.length),
        ((input.val.toPlanarHomMixedCode.toMultiGraph
          input.to_planar_hom_mixed_planar_valid.1).dartPair dart).1 = vertex := by
  intro vertex
  obtain ⟨⟨edge, side⟩, hvertex⟩ := hincident vertex
  let i := input.val.publicMixedIncidenceEquiv
    (Classical.choose input.property)
  refine ⟨(i.edge edge, !side), ?_⟩
  cases side with
  | false =>
      change (input.val.toGraph
        (Classical.choose input.property)).src edge = vertex at hvertex
      change (input.val.toPlanarHomMixedCode.toMultiGraph
        input.to_planar_hom_mixed_planar_valid.1).src (i.edge edge) = vertex
      simpa [i, PlanarCounting.Statement.toPlanarHomGraph] using
        i.src_eq edge |>.trans hvertex
  | true =>
      change (input.val.toGraph
        (Classical.choose input.property)).dst edge = vertex at hvertex
      change (input.val.toPlanarHomMixedCode.toMultiGraph
        input.to_planar_hom_mixed_planar_valid.1).dst (i.edge edge) = vertex
      simpa [i, PlanarCounting.Statement.toPlanarHomGraph] using
        i.dst_eq edge |>.trans hvertex

/-- Remove isolates without changing the source's public graph word
format or the order of retained edge occurrences. -/
noncomputable def caiFuXZZPlanarBipartiteActive
    (source : CaiFuXZZPlanarBipartiteSource) :
    CaiFuXZZPlanarBipartiteActiveSource := by
  let input := publicPrintedActivePlaneInput source.val
  refine ⟨⟨input, ?_⟩, ?_⟩
  · obtain ⟨side, hside⟩ := source.property
    exact caiFuXZZ_publicPrintedActive_proper source.val side hside
  · exact publicPrintedActivePlaneInput_noIsolates source.val

/-- The active graph has a source-paid standard-TM2 printer. Its output
is the same public graph code as the general active printer. -/
noncomputable def caiFuXZZPlanarBipartiteActiveProgram :
    Program CaiFuXZZPlanarBipartiteSource
      CaiFuXZZPlanarBipartiteActiveSource
      caiFuXZZPlanarBipartiteSourceBitEncoding
      caiFuXZZPlanarBipartiteActiveSourceBitEncoding := by
  let source := Program.eraseSubtype publicInputBits.toFinEncoding
    (fun input : PlaneGraphInput =>
      ∃ side : Fin input.val.vertices → Bool,
        SymPlGH.TwoSorted.IsProperSide input side)
  let raw := publicPrintedActivePlaneInputProgram.comp source
  let bipartite := raw.certifyOutput
      (predicate := fun active : PlaneGraphInput =>
        ∃ side : Fin active.val.vertices → Bool,
          SymPlGH.TwoSorted.IsProperSide active side) (by
    intro input
    obtain ⟨side, hside⟩ := input.property
    change ∃ activeSide :
        Fin (publicPrintedActivePlaneInput input.val).val.vertices → Bool,
      SymPlGH.TwoSorted.IsProperSide
        (publicPrintedActivePlaneInput input.val) activeSide
    exact caiFuXZZ_publicPrintedActive_proper input.val side hside)
  exact bipartite.certifyOutput
      (predicate := fun active : CaiFuXZZPlanarBipartiteSource =>
        Function.Surjective
          (SymPlGH.GHStatement.endVertex
            (active.val.val.toGraph
              (Classical.choose active.val.property)))) (by
    intro input
    change Function.Surjective
      (SymPlGH.GHStatement.endVertex
        ((publicPrintedActivePlaneInput input.val).val.toGraph
          (Classical.choose
            (publicPrintedActivePlaneInput input.val).property)))
    exact publicPrintedActivePlaneInput_noIsolates input.val)

/-- The active source program computes the active planar bipartite source. -/
@[simp] theorem caiFuXZZPlanarBipartiteActiveProgram_run
    (source : CaiFuXZZPlanarBipartiteSource) :
    caiFuXZZPlanarBipartiteActiveProgram.run source =
      caiFuXZZPlanarBipartiteActive source := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [caiFuXZZPlanarBipartiteActiveProgram,
    Program.certifyOutput_run_val, Program.comp_run,
    Program.eraseSubtype_run,
    publicPrintedActivePlaneInputProgram_run]
  rfl

end
end SymPlGH.Bridge
