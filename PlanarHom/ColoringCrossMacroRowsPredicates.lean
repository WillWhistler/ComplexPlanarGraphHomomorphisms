/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroRowsPredicates.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRows
public import PlanarHom.GeometricRowCertificate

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroRows
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
 def VertexGood (v : Vertex) : Prop := (row v).Nodup ∧ (row v).all (fun a=>decide ((graph.dartPair a).1=v))=true
 instance (v : Vertex) : Decidable (VertexGood v) := inferInstanceAs (Decidable (_ ∧ _))
 def DartGood (e : Edge) : Prop := ∀b : Bool,(row (graph.dartPair (e,b)).1)[position (e,b)]?=some (e,b)
 instance (e : Edge) : Decidable (DartGood e) := inferInstanceAs (Decidable (∀b : Bool,_))
end PlanarHom.ColoringCrossMacroRows
