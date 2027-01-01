module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockAllVertexAvoidance
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3ReplacementIndex
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZReplacementPublicQuery

/-! An unconditional public cubic planar query using the explicit
source-edge and local gadget edge-major order. Its cover value is exact;
printing its endpoint word in TM2 remains a separate algorithmic step. -/

@[expose] public section

namespace SymPlGH.Bridge
open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Complexity
open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Problem.GraphMatrix
variable {V E : Type} [DecidableEq (Dart E)]
    {G : PlanarHom.MultiGraph V E} [Fintype E]

/-- The plane input of the ordered replacement graph. -/
noncomputable def xzzFig3OrderedReplacementPlaneInput
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid
    (xzzFig3ReplacementOrderedGraphCode edge R s t)
    (xzzFiniteGraphCode_planarValid _ _ _
      (xzzFig3ReplacedGraph_planar_of_blocks R s t hhost
        (xzzFig3SBlock_planarEdgeGadget s)
        (xzzFig3SBlock_planarEdgeGadget t)))

/-- The ordered replacement plane input has the ordered replacement graph code. -/
@[simp] theorem xzzFig3OrderedReplacementPlaneInput_code
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar) :
    (xzzFig3OrderedReplacementPlaneInput edge R s t hhost).val.toPlanarHomCode =
      xzzFig3ReplacementOrderedGraphCode edge R s t := by
  rfl

/-- Every vertex of the ordered replacement plane input has degree three. -/
theorem xzzFig3OrderedReplacementPlaneInput_cubic
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar) :
    ∀ vertex : Fin (xzzFig3OrderedReplacementPlaneInput edge R s t hhost).val.vertices,
      PlanarHom.GraphDegreeMachines.degree
        (xzzFig3OrderedReplacementPlaneInput edge R s t hhost).val.toPlanarHomMixedCode
        vertex.val = 3 := by
  let input := xzzFig3OrderedReplacementPlaneInput edge R s t hhost
  intro vertex
  have hvalid : input.val.Valid := Classical.choose input.property
  have hdegree := SymPlGH.GHStatement.GraphCode.degree_eq_mixedDegree
    input.val hvalid vertex
  have hi := (input.val.publicPlanarHomIncidenceEquiv hvalid).degree_eq vertex
  let i := xzzFiniteGraphCodeIncidenceEquiv
    (xzzFig3ReplacedGraph R s t)
    (xzzFig3ReplacementVertexCardIndex edge R s t)
    (xzzFig3ReplacementEdgeCardIndex edge R s t)
  have hc := xzzFig3ReplacedGraph_cubic R s t (i.vertex.symm vertex)
  have hci := i.degree_eq (i.vertex.symm vertex)
  have hv : i.vertex (i.vertex.symm vertex) = vertex := i.vertex.apply_symm_apply vertex
  rw [hv] at hci
  exact hdegree.symm.trans (hi.symm.trans (hci.trans hc))

/-- The bipartition side of a vertex of the ordered replacement code. -/
noncomputable def xzzFig3ReplacementOrderedGraphCodeSide
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ) :
    Fin (xzzFig3ReplacementOrderedGraphCode edge R s t).vertices → Bool :=
  fun v => xzzFig3ReplacedSide R s t
    ((xzzFiniteGraphCodeIncidenceEquiv (xzzFig3ReplacedGraph R s t)
      (xzzFig3ReplacementVertexCardIndex edge R s t)
      (xzzFig3ReplacementEdgeCardIndex edge R s t)).vertex.symm v)

/-- Every edge of the ordered replacement graph joins vertices of different sides. -/
theorem xzzFig3ReplacementOrderedGraphCode_bipartite
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ) :
    ∀ occurrence,
      xzzFig3ReplacementOrderedGraphCodeSide edge R s t
        (((xzzFig3ReplacementOrderedGraphCode edge R s t).toMultiGraph
          (xzzFig3ReplacementOrderedGraphCode_valid edge R s t)).src occurrence) ≠
      xzzFig3ReplacementOrderedGraphCodeSide edge R s t
        (((xzzFig3ReplacementOrderedGraphCode edge R s t).toMultiGraph
          (xzzFig3ReplacementOrderedGraphCode_valid edge R s t)).dst occurrence) := by
  let i := xzzFiniteGraphCodeIncidenceEquiv (xzzFig3ReplacedGraph R s t)
    (xzzFig3ReplacementVertexCardIndex edge R s t)
    (xzzFig3ReplacementEdgeCardIndex edge R s t)
  intro occurrence
  have h := xzzFig3ReplacedGraph_bipartite R s t (i.edge.symm occurrence)
  have hs := i.symm.src_eq occurrence
  have hd := i.symm.dst_eq occurrence
  change (xzzFig3ReplacedGraph R s t).src (i.edge.symm occurrence) =
    i.vertex.symm (((xzzFig3ReplacementOrderedGraphCode edge R s t).toMultiGraph
      (xzzFig3ReplacementOrderedGraphCode_valid edge R s t)).src occurrence) at hs
  change (xzzFig3ReplacedGraph R s t).dst (i.edge.symm occurrence) =
    i.vertex.symm (((xzzFig3ReplacementOrderedGraphCode edge R s t).toMultiGraph
      (xzzFig3ReplacementOrderedGraphCode_valid edge R s t)).dst occurrence) at hd
  change xzzFig3ReplacedSide R s t
      (i.vertex.symm (((xzzFig3ReplacementOrderedGraphCode edge R s t).toMultiGraph
        (xzzFig3ReplacementOrderedGraphCode_valid edge R s t)).src occurrence)) ≠
    xzzFig3ReplacedSide R s t
      (i.vertex.symm (((xzzFig3ReplacementOrderedGraphCode edge R s t).toMultiGraph
        (xzzFig3ReplacementOrderedGraphCode_valid edge R s t)).dst occurrence))
  rw [←hs, ←hd]
  exact h

/-- The ordered replacement plane input is bipartite. -/
theorem xzzFig3OrderedReplacementPlaneInput_bipartite
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar) :
    ∃ side : Fin (xzzFig3OrderedReplacementPlaneInput edge R s t hhost).val.vertices → Bool,
      SymPlGH.TwoSorted.IsProperSide
        (xzzFig3OrderedReplacementPlaneInput edge R s t hhost) side := by
  let input := xzzFig3OrderedReplacementPlaneInput edge R s t hhost
  let side : Fin input.val.vertices → Bool :=
    xzzFig3ReplacementOrderedGraphCodeSide edge R s t
  refine ⟨side, ?_⟩
  intro occurrence
  change side ((input.val.toGraph (Classical.choose input.property)).src occurrence) ≠
    side ((input.val.toGraph (Classical.choose input.property)).dst occurrence)
  simpa [side, input, xzzFig3OrderedReplacementPlaneInput,
    PlaneGraphInput.ofPlanarHomPlanarValid,
    GraphCode.toGraph, GraphCode.ofPlanarHomCode,
    GraphCode.toPlanarHomCode, GraphCode.toMultiGraph] using
    xzzFig3ReplacementOrderedGraphCode_bipartite edge R s t occurrence

/-- The public cubic planar query of the ordered replacement graph. -/
noncomputable def xzzFig3OrderedReplacementPublicCubicQuery
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar) :
    CaiFuXZZCubicBipartitePlaneSource :=
  ⟨xzzFig3OrderedReplacementPlaneInput edge R s t hhost,
    ⟨xzzFig3OrderedReplacementPlaneInput_cubic edge R s t hhost,
      xzzFig3OrderedReplacementPlaneInput_bipartite edge R s t hhost⟩⟩

/-- The vertex covers of the ordered replacement plane input are as many as the covers of the
    replaced graph. -/
theorem xzzFig3OrderedReplacementPublicCubicQuery_coverCard
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar) :
    Nat.card {cover : Finset
        (Fin (xzzFig3OrderedReplacementPlaneInput edge R s t hhost).val.vertices) //
      GraphVertexCover
        (edgesOfCode (PlaneGraphInput.toLocalGraphCode
          (xzzFig3OrderedReplacementPlaneInput edge R s t hhost))) cover} =
      Nat.card {selected //
        XzzGraphCover (xzzFig3ReplacedGraph R s t) selected} := by
  calc
    _ = Nat.card {selected :
        Fin (xzzFig3ReplacementOrderedGraphCode edge R s t).vertices → Bool //
        XzzGraphCover
          ((xzzFig3ReplacementOrderedGraphCode edge R s t).toMultiGraph
            (xzzFig3ReplacementOrderedGraphCode_valid edge R s t)) selected} := by
          convert xzzPublicVertexCover_card_eq_planarHomCode
            (xzzFig3OrderedReplacementPlaneInput edge R s t hhost) using 1
          simp [xzzFig3OrderedReplacementPlaneInput,
            PlaneGraphInput.ofPlanarHomPlanarValid,
            GraphCode.ofPlanarHomCode, GraphCode.toPlanarHomCode]
    _ = _ := xzzFig3ReplacementOrderedGraphCode_coverCard edge R s t

/-- The local code of a public input is its numeric underlying code. -/
theorem xzzPublicLocalCode_eq_numericUnderlying
    (input : PlaneGraphInput) :
    SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
      input.val.toPlanarHomMixedCode.underlying
      (input.val.toPlanarHomMixedCode.underlying_valid
        (input.to_planar_hom_mixed_planar_valid).1) =
      PlaneGraphInput.toLocalGraphCode input := by
  rw [PlaneGraphInput.toLocalGraphCode_eq_ofEdges]
  unfold SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
  congr 1
  simp only [SymPlGH.Problem.GraphMatrix.sourceEdges, publicEndpointRow,
    GraphCode.toPlanarHomMixedCode_underlying,
    GraphCode.toGraph, GraphCode.toPlanarHomCode]
  apply List.ofFn_inj.mpr
  funext edge
  apply Prod.ext <;> apply Fin.ext <;>
    simp [GraphCode.toPlanarHomMixedCode,
      PlanarHom.Complexity.MixedCode.underlying, Fin.cast]

/-- The deterministic edge-major public query has the exact rational
vertex-cover value of the literal replacement graph. -/
theorem xzzFig3OrderedReplacementPublicCubicQuery_value
    (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) (s t : ℕ)
    (hhost : (caiFuXZZDoublePolygon R).Planar) :
    caiFuXZZPublicVertexCoverValue
      (xzzFig3OrderedReplacementPublicCubicQuery edge R s t hhost) =
        (Nat.card {selected //
          XzzGraphCover (xzzFig3ReplacedGraph R s t) selected} : ℚ) := by
  unfold caiFuXZZPublicVertexCoverValue
  change (Nat.card {cover : Finset
      (Fin (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
        (xzzFig3OrderedReplacementPlaneInput edge R s t hhost).val.toPlanarHomMixedCode.underlying
        ((xzzFig3OrderedReplacementPlaneInput edge R s t hhost).val.toPlanarHomMixedCode.underlying_valid
          ((xzzFig3OrderedReplacementPlaneInput edge R s t hhost).to_planar_hom_mixed_planar_valid).1)).val.variableCount) //
      GraphVertexCover
        (edgesOfCode
          (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
            (xzzFig3OrderedReplacementPlaneInput edge R s t hhost).val.toPlanarHomMixedCode.underlying
            ((xzzFig3OrderedReplacementPlaneInput edge R s t hhost).val.toPlanarHomMixedCode.underlying_valid
              ((xzzFig3OrderedReplacementPlaneInput edge R s t hhost).to_planar_hom_mixed_planar_valid).1))) cover} : ℚ) = _
  rw [xzzPublicLocalCode_eq_numericUnderlying]
  exact_mod_cast xzzFig3OrderedReplacementPublicCubicQuery_coverCard
    edge R s t hhost

end SymPlGH.Bridge
