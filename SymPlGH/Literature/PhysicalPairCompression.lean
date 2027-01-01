module

public import SymPlGH.Core.ProjectionPartialTraceRange
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Tensor.Category.TensorPow
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
/-!
# The one-leg crossing trace on a retract

Passage naturality lets the projector on the traced leg pass to
the retained leg. The split inclusion and retraction cancel on the
retained sector.
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory Matrix
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct Kronecker

noncomputable section

universe u v i j k

variable {C : Type u} [Category.{v} C]
variable (H : C ⥤ ModuleCat.{0} ℂ)
variable {X Y Z : C} {I : Type i} {J : Type j} {K : Type k}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Matrix of the represented map in the indicated source and target
bases. -/
def physicalMapRead (basisX : Module.Basis I ℂ (H.obj X)) (basisY : Module.Basis J ℂ (H.obj Y))
    (f : X ⟶ Y) : Matrix J I ℂ :=
  LinearMap.toMatrix basisX basisY (H.map f).hom

/-- The physical readout of the identity is the identity matrix. -/
@[simp]
theorem physicalMapRead_id (basisX : Module.Basis I ℂ (H.obj X)) :
    physicalMapRead H basisX basisX (𝟙 X) = 1 := by
  rw [physicalMapRead, CategoryTheory.Functor.map_id]
  exact LinearMap.toMatrix_id basisX

/-- The matrix read of a composite in chosen bases is the product of the matrix reads. -/
theorem physicalMapRead_comp [Fintype K] [DecidableEq K]
    (basisX : Module.Basis I ℂ (H.obj X)) (basisY : Module.Basis J ℂ (H.obj Y))
    (basisZ : Module.Basis K ℂ (H.obj Z)) (f : X ⟶ Y) (g : Y ⟶ Z) :
    physicalMapRead H basisX basisZ (f ≫ g) =
      physicalMapRead H basisY basisZ g * physicalMapRead H basisX basisY f := by
  simp only [physicalMapRead, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.toMatrix_comp basisX basisY basisZ]

variable [MonoidalCategory C] [H.Monoidal]

end

end SymPlGH
