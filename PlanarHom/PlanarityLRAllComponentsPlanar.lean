module

public import PlanarHom.PlanarityLRComponentPlanarityRecovery
public import PlanarHom.PlanarityLRGlobalComponents
public import PlanarHom.PlaneDrawingEdgeless

/-!
# Every accepted DFS component is planar

An edge-bearing component uses its actual selected base dart and the
accepted component drawing. A component with no edge occurrence uses the
finite edgeless drawing, so isolated vertices are included.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn PlanarityLRDirect
open PlanarityLRRawConstraints PlanarityLRConstraints

theorem all_componentGraphs_planar_of_accept
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (haccept : (decideAligned g).1 = true) (r : Root g) :
    (componentGraph g hg r.val.val).Planar := by
  by_cases he : Nonempty (ComponentEdge g r.val.val)
  · obtain ⟨e⟩ := he
    have hroot : componentRoot g
        (dartHost g (typedOutward g e.val)) = r.val.val := by
      rw [dartHost_typedOutward]
      exact e.property
    have hp := componentGraph_planar_of_accept g hg
      (typedOutward g e.val) haccept
    rw [hroot] at hp
    exact hp
  · letI : IsEmpty (ComponentEdge g r.val.val) :=
      ⟨fun e => he ⟨e⟩⟩
    letI : Finite (ComponentVertex g r.val.val) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    exact MultiGraph.planar_of_isEmpty_edges (componentGraph g hg r.val.val)

end PlanarHom.PlanarityLRRealization
