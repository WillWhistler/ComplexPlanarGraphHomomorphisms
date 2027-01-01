module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetValue
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import SymPlGH.Statement.PlaneGraphEdgewiseReverse
public import SymPlGH.Statement.PlaneGraphRelabel
public import PlanarHom.PlanarRibbonExistence
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomSemantics
public import PlanarHom.PlanarTransport

/-!
# Plane preservation of the two-centre query

The four-edge replacement is two parallel copies of each source edge,
subdivided once and with the second half of each path reoriented towards
its private right-shore centre. The copied ribbon theorem constructs the
parallel curves for every finite source plane drawing.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.Problem.GraphMatrix
open PlanarCounting.Statement

/-- The multigraph read from the validated source edge list. -/
def gramSourceGraph (source : Code) :
    PlanarHom.MultiGraph
      (Fin source.val.variableCount)
      (Fin (edgesOfCode source).length) where
  src e := (edgesOfCode source)[e].1
  dst e := (edgesOfCode source)[e].2

/-- Extracting checked endpoints only changes the edge index type. -/
def gramSourceGraphIncidenceEquiv (source : Code) :
    PlanarHom.MultiGraph.IncidenceEquiv
      source.toPlanarHomMultiGraph (gramSourceGraph source) where
  vertex := Equiv.refl _
  edge := Fin.castOrderIso (edgesOfCode_length source).symm
  src_eq e := by
    apply Fin.ext
    simp [gramSourceGraph, edgesOfCode,
      SymPlGH.Problem.GraphMatrix.Code.toPlanarHomMultiGraph,
      SymPlGH.Problem.CSP.RawInstance.variableAt,
      SymPlGH.Problem.CSP.RawInstance.constraintAt,
      SymPlGH.Encoding.Table.boundedEntry,
      SymPlGH.Encoding.Table.entry]
    rfl
  dst_eq e := by
    apply Fin.ext
    simp [gramSourceGraph, edgesOfCode,
      SymPlGH.Problem.GraphMatrix.Code.toPlanarHomMultiGraph,
      SymPlGH.Problem.CSP.RawInstance.variableAt,
      SymPlGH.Problem.CSP.RawInstance.constraintAt,
      SymPlGH.Encoding.Table.boundedEntry,
      SymPlGH.Encoding.Table.entry]
    rfl

/-- If the source code's multigraph is planar, so is its Gram source graph. -/
theorem gramSourceGraph_planar (source : Code)
    (h : source.toPlanarHomMultiGraph.Planar) :
    (gramSourceGraph source).Planar :=
  (gramSourceGraphIncidenceEquiv source).planar_iff.mp h

/-- The two parallel copies and their single subdivisions. -/
def gramSubdividedGraph (source : Code) :
    PlanarCounting.Statement.MultiGraph
      (Fin source.val.variableCount ⊕
        (Fin (edgesOfCode source).length × Fin 2))
      ((Fin (edgesOfCode source).length × Fin 2) × Bool) :=
  fromPlanarHomGraph (((gramSourceGraph source).thicken 2).subdivide)

/-- The second half of each subdivided copy is oriented from the old
right endpoint towards the private centre. -/
def gramOrientedGraph (source : Code) :=
  (gramSubdividedGraph source).reorient (fun edge => edge.2)

/-- Edge occurrence `(e,copy,half)` becomes slot `2*copy+half` of `e`. -/
def gramTwoCentreEdgeEquiv (m : ℕ) :
    ((Fin m × Fin 2) × Bool) ≃ Fin (m * 4) :=
  ((Equiv.prodAssoc (Fin m) (Fin 2) Bool).trans
    (Equiv.prodCongr (Equiv.refl (Fin m))
      ((Equiv.prodCongr (Equiv.refl (Fin 2)) finTwoEquiv.symm).trans
        finProdFinEquiv))).trans finProdFinEquiv

/-- The edge numbering sends `((e, copy), half)` to the index of `(e, (copy, half))` in
    lexicographic order. -/
theorem gramTwoCentreEdgeEquiv_pair (m : ℕ)
    (e : Fin m) (copy : Fin 2) (half : Bool) :
    gramTwoCentreEdgeEquiv m ((e, copy), half) =
      finProdFinEquiv
        (e, finProdFinEquiv (copy, finTwoEquiv.symm half)) := rfl

/-- Vertex labels keep old vertices and flatten edge-copy pairs. -/
def gramTwoCentreVertexEquiv (source : Code) :
    (Fin source.val.variableCount ⊕
      (Fin (edgesOfCode source).length × Fin 2)) ≃
      (Fin (gramTwoCentreGraphCode source).leftVertices ⊕
        Fin (gramTwoCentreGraphCode source).rightVertices) :=
  Equiv.sumCongr (Equiv.refl _)
    finProdFinEquiv

/-- Edge labels flatten the four slots into the actual printed edge list. -/
def gramTwoCentreTargetEdgeEquiv (source : Code) :
    ((Fin (edgesOfCode source).length × Fin 2) × Bool) ≃
      Fin (gramTwoCentreGraphCode source).edges.length :=
  (gramTwoCentreEdgeEquiv (edgesOfCode source).length).trans
    (finCongr (gramTwoCentreGraphCode_edges_length source).symm)

/-- The target edge equivalence agrees with the edge numbering up to a cast. -/
@[simp] theorem gramTwoCentreTargetEdgeEquiv_cast (source : Code)
    (i : (Fin (edgesOfCode source).length × Fin 2) × Bool) :
    Fin.cast (gramTwoCentreGraphCode_edges_length source)
        (gramTwoCentreTargetEdgeEquiv source i) =
      gramTwoCentreEdgeEquiv (edgesOfCode source).length i := by
  simp [gramTwoCentreTargetEdgeEquiv]

/-- The target edge equivalence keeps edge numbers. -/
@[simp] theorem gramTwoCentreTargetEdgeEquiv_val (source : Code)
    (i : (Fin (edgesOfCode source).length × Fin 2) × Bool) :
    (gramTwoCentreTargetEdgeEquiv source i).val =
      (gramTwoCentreEdgeEquiv (edgesOfCode source).length i).val := by
  exact congrArg Fin.val
    (gramTwoCentreTargetEdgeEquiv_cast source i)

/-- The target edge equivalence is the cast edge numbering. -/
theorem gramTwoCentreTargetEdgeEquiv_apply (source : Code)
    (i : (Fin (edgesOfCode source).length × Fin 2) × Bool) :
    gramTwoCentreTargetEdgeEquiv source i =
      Fin.cast (gramTwoCentreGraphCode_edges_length source).symm
        (gramTwoCentreEdgeEquiv (edgesOfCode source).length i) := by
  rfl

/-- The typed edge at slot `(e, k)` joins the chosen endpoint of source edge `e` to the chosen
    centre and records whether it is conjugated. -/
theorem gramTwoCentreTypedEdges_get (source : Code)
    (pair : Fin (edgesOfCode source).length × Fin 4) :
    (gramTwoCentreTypedEdges source).get
        (Fin.cast (gramTwoCentreTypedEdges_length source).symm
          (finProdFinEquiv pair)) =
      ((if gramSlotSecondEndpoint pair.2 then
          (edgesOfCode source)[pair.1].2
        else (edgesOfCode source)[pair.1].1,
        finProdFinEquiv
          (pair.1, if gramSlotSecondCentre pair.2 then 1 else 0)),
       gramSlotConjugate pair.2) := by
  unfold gramTwoCentreTypedEdges
  rw [List.get_ofFn]
  simp only [Fin.cast_cast, Fin.cast_eq_self,
    Equiv.symm_apply_apply]

private theorem gramTwoCentreGraphCode_src_slot (source : Code)
    (pair : Fin (edgesOfCode source).length × Fin 4) :
    ((gramTwoCentreGraphCode source).toGraph
      (gramTwoCentreGraphCode_valid source)).src
        (Fin.cast (gramTwoCentreGraphCode_edges_length source).symm
          (finProdFinEquiv pair)) =
      Sum.inl (if gramSlotSecondEndpoint pair.2 then
        (edgesOfCode source)[pair.1].2 else
        (edgesOfCode source)[pair.1].1) := by
  simp [GraphCode.toGraph, gramTwoCentreGraphCode,
    graphCodeOfTypedLabelledEdges]
  simpa [Fin.cast, finProdFinEquiv] using congrArg (fun edge => edge.1.1)
    (gramTwoCentreTypedEdges_get source pair)

private theorem gramTwoCentreGraphCode_dst_slot (source : Code)
    (pair : Fin (edgesOfCode source).length × Fin 4) :
    ((gramTwoCentreGraphCode source).toGraph
      (gramTwoCentreGraphCode_valid source)).dst
        (Fin.cast (gramTwoCentreGraphCode_edges_length source).symm
          (finProdFinEquiv pair)) =
      Sum.inr (finProdFinEquiv
        (pair.1, if gramSlotSecondCentre pair.2 then 1 else 0)) := by
  simp [GraphCode.toGraph, gramTwoCentreGraphCode,
    graphCodeOfTypedLabelledEdges]
  simpa [Fin.cast, finProdFinEquiv] using congrArg (fun edge => edge.1.2)
    (gramTwoCentreTypedEdges_get source pair)

private theorem gramTwoCentre_incidence_src (source : Code)
    (i : (Fin (edgesOfCode source).length × Fin 2) × Bool) :
    ((gramTwoCentreGraphCode source).toGraph
      (gramTwoCentreGraphCode_valid source)).src
        (gramTwoCentreTargetEdgeEquiv source i) =
      gramTwoCentreVertexEquiv source ((gramOrientedGraph source).src i) := by
  rcases i with ⟨⟨e, copy⟩, half⟩
  rw [gramTwoCentreTargetEdgeEquiv_apply,
    gramTwoCentreEdgeEquiv_pair,
    gramTwoCentreGraphCode_src_slot]
  fin_cases copy <;> cases half
  all_goals
    simp [gramTwoCentreVertexEquiv, gramOrientedGraph,
      gramSubdividedGraph, fromPlanarHomGraph, gramSourceGraph,
      gramSlotSecondEndpoint, finProdFinEquiv, finTwoEquiv,
      PlanarCounting.Statement.MultiGraph.reorient,
      PlanarHom.MultiGraph.subdivide, PlanarHom.MultiGraph.thicken]
    rfl

private theorem gramTwoCentre_incidence_dst (source : Code)
    (i : (Fin (edgesOfCode source).length × Fin 2) × Bool) :
    ((gramTwoCentreGraphCode source).toGraph
      (gramTwoCentreGraphCode_valid source)).dst
        (gramTwoCentreTargetEdgeEquiv source i) =
      gramTwoCentreVertexEquiv source ((gramOrientedGraph source).dst i) := by
  rcases i with ⟨⟨e, copy⟩, half⟩
  rw [gramTwoCentreTargetEdgeEquiv_apply,
    gramTwoCentreEdgeEquiv_pair,
    gramTwoCentreGraphCode_dst_slot]
  fin_cases copy <;> cases half
  all_goals
    simp [gramTwoCentreVertexEquiv, gramOrientedGraph,
      gramSubdividedGraph, fromPlanarHomGraph, gramSourceGraph,
      gramSlotSecondCentre, finProdFinEquiv, finTwoEquiv,
      PlanarCounting.Statement.MultiGraph.reorient,
      PlanarHom.MultiGraph.subdivide, PlanarHom.MultiGraph.thicken]
    apply congrArg Sum.inr
    apply Fin.ext
    simp

/-- The printed query graph is the relabelled, edgewise reoriented
subdivision of two parallel source edge copies. -/
theorem gramTwoCentreGraphCode_graph (source : Code) :
    (gramTwoCentreGraphCode source).toGraph
        (gramTwoCentreGraphCode_valid source) =
      (gramOrientedGraph source).relabel
        (gramTwoCentreVertexEquiv source)
        (gramTwoCentreTargetEdgeEquiv source) := by
  let G := (gramTwoCentreGraphCode source).toGraph
    (gramTwoCentreGraphCode_valid source)
  let H := (gramOrientedGraph source).relabel
    (gramTwoCentreVertexEquiv source)
    (gramTwoCentreTargetEdgeEquiv source)
  have hsrc : G.src = H.src := by
    funext f
    have h := gramTwoCentre_incidence_src source
      ((gramTwoCentreTargetEdgeEquiv source).symm f)
    simpa [G, H, MultiGraph.relabel] using h
  have hdst : G.dst = H.dst := by
    funext f
    have h := gramTwoCentre_incidence_dst source
      ((gramTwoCentreTargetEdgeEquiv source).symm f)
    simpa [G, H, MultiGraph.relabel] using h
  change G = H
  change (MultiGraph.mk G.src G.dst) = (MultiGraph.mk H.src H.dst)
  exact (MultiGraph.mk.injEq G.src G.dst H.src H.dst).mpr
    ⟨hsrc, hdst⟩

/-- Every planar checked source graph yields a valid plane query for the
two-centre construction, including source loops and parallel occurrences. -/
theorem gramTwoCentreGraphCode_plane (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) :
    ∃ h : (gramTwoCentreGraphCode source).Valid,
      ((gramTwoCentreGraphCode source).toGraph h).IsPlane := by
  let G := gramSourceGraph source
  have hG : G.Planar := gramSourceGraph_planar source hsource
  have hparallel : (G.thicken 2).Planar := hG.thicken 2
  have hsubdivided : ((G.thicken 2).subdivide).Planar :=
    hparallel.subdivide
  have hlocal : (gramSubdividedGraph source).IsPlane :=
    fromPlanarHomGraph_isPlane hsubdivided
  have horiented : (gramOrientedGraph source).IsPlane :=
    hlocal.reorient (fun edge => edge.2)
  have htarget := horiented.relabel
    (gramTwoCentreVertexEquiv source)
    (gramTwoCentreTargetEdgeEquiv source)
  refine ⟨gramTwoCentreGraphCode_valid source, ?_⟩
  rw [gramTwoCentreGraphCode_graph]
  exact htarget

/-- The proof of planarity is erased from the public graph word. -/
def gramTwoCentrePlaneInput (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) : PlaneInput :=
  ⟨gramTwoCentreGraphCode source,
    gramTwoCentreGraphCode_plane source hsource⟩

/-- The two-centre plane input has the two-centre graph code. -/
@[simp] theorem gramTwoCentrePlaneInput_code (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) :
    (gramTwoCentrePlaneInput source hsource).val =
      gramTwoCentreGraphCode source := rfl

end SymPlGH.TwoSorted
