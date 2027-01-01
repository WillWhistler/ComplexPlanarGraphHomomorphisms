module

public import PlanarHom.PlanarityLRAllComponentsPlanar
public import PlanarHom.PlaneDrawingFiniteDisjointUnion

/-!
# Recovering planarity of the full input multigraph

The finite disjoint union of the actual DFS-component graphs reindexes to
the original occurrence graph. Every isolated vertex and every edge
occurrence is retained by the two sigma equivalences.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityLRConstraints

def componentFamilyIncidenceEquiv
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    MultiGraph.IncidenceEquiv
      (MultiGraph.finiteDisjointUnion
        (fun r : Root g => componentGraph g hg r.val.val))
      (g.toMultiGraph hg) where
  vertex := componentVertexSigmaEquiv g
  edge := componentEdgeSigmaEquiv g hg
  src_eq e := by cases e; rfl
  dst_eq e := by cases e; rfl

/-- Acceptance of the literal LR constraints implies ordinary topological
planarity of the entire input graph, including disconnected and edgeless
inputs with loops and parallel edge occurrences. -/
theorem inputGraph_planar_of_accept
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (haccept : (decideAligned g).1 = true) :
    (g.toMultiGraph hg).Planar := by
  letI : Finite (Root g) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hV (r : Root g) : Finite (ComponentVertex g r.val.val) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hE (r : Root g) : Finite (ComponentEdge g r.val.val) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hfamily :
      (MultiGraph.finiteDisjointUnion
        (fun r : Root g => componentGraph g hg r.val.val)).Planar :=
    MultiGraph.finiteDisjointUnion_planar hV hE
      (fun r : Root g => componentGraph g hg r.val.val)
      (all_componentGraphs_planar_of_accept g hg haccept)
  exact (componentFamilyIncidenceEquiv g hg).planar_iff.mp hfamily

/-- On a valid mixed graph code, the actual LR decision is equivalent to
the abstract plane-drawing promise of the original occurrence graph. -/
theorem decideAligned_accepts_iff_planarValid
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (decideAligned g).1 = true ↔ g.PlanarValid bt ut := by
  constructor
  · intro haccept
    exact (MixedCode.planarValid_iff g hg).mpr
      (inputGraph_planar_of_accept g hg haccept)
  · exact planar_decideAligned_accepts g

end PlanarHom.PlanarityLRRealization
