/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringFramedRowsEuler.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringFramedFaceProgramCorrectness
public import PlanarHom.ColoringFramedFinalFaceEuler

/-! Full Euler for the literal canonical augmented canvas rotation. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.ColoringEmitter.FramedCanvas
open FinitePermutationCycles ParsimoniousNorOneInThree

 theorem fullRows_euler (f : NumericFormula) (hf : NumericValid f) (hn : 0<f.1) :
    Fintype.card (Vertex f)+count (fullRows f).facePerm=Fintype.card (Edge f)+2 := by
  rw [fullRows_face_eq_finalFace f hf]
  exact finalFace_euler f hf hn

 theorem fullRows_euler_of_nonempty (f : NumericFormula) (hf : NumericValid f) (hne : f.2≠[]) :
    Fintype.card (Vertex f)+count (fullRows f).facePerm=Fintype.card (Edge f)+2 := by
  rw [fullRows_face_eq_finalFace f hf]
  exact finalFace_euler_of_nonempty f hf hne

end PlanarHom.ColoringEmitter.FramedCanvas
