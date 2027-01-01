module

public import SymPlGH.Problem.Ising.IsingSpinSiteCorrectness
public import SymPlGH.Problem.Planar.PlanarHomComparison

/-!
# Costed construction of an official spin-site query

A physical graph-code writer and a physical aligned site-list writer
produce the exact `SitePlaneGraphInput` consumed by the fixed-field
Ising evaluator. Planarity and list-length proofs add no output bits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- The site query of a graph with requested sites. -/
def siteQueryOfGraph
    (graph : PlaneGraphInput)
    (sites : Fin graph.val.vertices → Bool) : SitePlaneGraphInput :=
  ⟨(graph.val.toPlanarHomCode, List.ofFn sites),
    ⟨graph.to_planar_hom_planar_valid,
      by simp [GraphCode.toPlanarHomCode]⟩⟩

/-- The official graph-plus-site query evaluates the requested
insertion sum on its original graph and vertex sites. -/
theorem requestedSpinIsingValue_siteQueryOfGraph
    (field : ExactFieldPresentation) (weight : field.K)
    (graph : PlaneGraphInput)
    (sites : Fin graph.val.vertices → Bool) :
    requestedSpinIsingValue field weight
        (siteQueryOfGraph graph sites).publicGraph
        (siteQueryOfGraph graph sites).sites =
      requestedSpinIsingValue field weight graph sites := by
  classical
  cases graph with
  | mk code h =>
      cases code
      simp only [requestedSpinIsingValue,
        siteQueryOfGraph,
        SitePlaneGraphInput.publicGraph,
        PlaneGraphInput.ofPlanarHomPlanarValid,
        GraphCode.ofPlanarHomCode,
        GraphCode.toPlanarHomCode]
      congr 1
      funext vertex
      simp only [SitePlaneGraphInput.sites,
        List.get_eq_getElem, List.getElem_ofFn]
      congr 1

/-- Two source-paid writers suffice to construct the official
promised query word. -/
theorem fp_siteQueryOfGraph
    {Input : Type} (encoding : PlanarHom.Complexity.BitEncoding Input)
    (graph : Input → PlaneGraphInput)
    (sites : (input : Input) →
      Fin (graph input).val.vertices → Bool)
    (hgraph : FP encoding
      PlanarHom.Complexity.GraphCode.encoding
      (fun input => (graph input).val.toPlanarHomCode))
    (hsites : FP encoding BitEncoding.bool.list
      (fun input => List.ofFn (sites input))) :
    FP encoding sitePlaneEncoding
      (fun input => siteQueryOfGraph (graph input)
        (sites input)) := by
  exact (hgraph.pair hsites).transportOutput
    (fun _ => rfl)

/-- The constructed query calls the exact planar Ising
evaluator with no extra algorithmic hypothesis. -/
theorem fp_requestedSpinIsingValue_of_siteWriters
    {Input : Type} (encoding : PlanarHom.Complexity.BitEncoding Input)
    (field : ExactFieldPresentation) (weight : field.K)
    (graph : Input → PlaneGraphInput)
    (sites : (input : Input) →
      Fin (graph input).val.vertices → Bool)
    (hgraph : FP encoding
      PlanarHom.Complexity.GraphCode.encoding
      (fun input => (graph input).val.toPlanarHomCode))
    (hsites : FP encoding BitEncoding.bool.list
      (fun input => List.ofFn (sites input))) :
    FP encoding (numberFieldEncoding field.planarHomBasis)
      (fun input => requestedSpinIsingValue field weight
        (graph input) (sites input)) := by
  have hquery := (fp_siteQueryOfGraph encoding graph sites
    hgraph hsites).comp (fp_requestedSpinIsingValue field weight)
  exact hquery.congr (fun input =>
    requestedSpinIsingValue_siteQueryOfGraph field weight
      (graph input) (sites input))

end SymPlGH.GHStatement
