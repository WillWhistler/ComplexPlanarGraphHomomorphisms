/-
Adapted from `planar-homomorphisms-lean/PlanarHom/FisherInheritedRowCorrectness.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import PlanarHom.FisherInheritedRowSemantics
public import PlanarHom.FisherInheritedRowMachines
public import PlanarHom.FisherNumericInheritedEuler
public import PlanarHom.PlanarityRowPfaffianOrientation

/-! ordinary-input orientation correctness for the actual inherited Fisher
row/face compiler. Source planarity supplies the proved finite component Euler
identity; the runtime program receives no geometric or rotation witness. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.FisherInheritedRowCode
open Complexity MultiGraph MultiGraph.Kasteleyn
variable {g : MixedCode} {bt ut : ℕ}

 theorem orientationLog_isPfaffian (hp : g.PlanarValid bt ut) :
    ((FisherCodePipeline.code g).toMultiGraph (FisherCodePipeline.valid hp.1)).IsPfaffianOrientation
      (fun e=>logOrientation (orientationLog g) e.val) :=
  PlanarityRowFaceCode.orientationLog_isPfaffian (FisherCodePipeline.code g) (FisherCodePipeline.valid hp.1)
    (inheritedRows g) (typedInheritedRows g hp.1) (inheritedRows_realizes g hp.1) (componentEuler hp)

end PlanarHom.FisherInheritedRowCode
