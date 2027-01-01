module

public import SymPlGH.Literature.NeutralReconstructionUnitary
public import SymPlGH.Core.Code.CodeDiagramCompletionMonoidal
public import SymPlGH.Tensor.Category.TensorPow
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import SymPlGH.Literature.PhysicalPairCompression
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Action.Monoidal

/-!
# The compact group of a finite-dimensional fibre

The unitary monoidal automorphisms of a strong fibre are the closed subgroup
of component matrices satisfying naturality, the unit and the tensorator
equations. The topology is the topology of the matrix entries in each object.
The resulting group acts continuously and unitarily, in the supplied bases,
on every fibre. A tensor generator detects the group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (F : C ⥤ ModuleCat.{0} ℂ) [F.Monoidal]
variable {d : C → ℕ} (B : ∀ X, Module.Basis (Fin (d X)) ℂ (F.obj X))

/-- Families of unitary matrices on the fibres of the objects. -/
abbrev UnitaryComponents (d : C → ℕ) := ∀ X, Matrix.unitaryGroup (Fin (d X)) ℂ

abbrev NeutralReconstructionGroup.component (X : C) :
    UnitaryComponents d →* Matrix.unitaryGroup (Fin (d X)) ℂ :=
  Pi.evalMonoidHom (fun X => Matrix.unitaryGroup (Fin (d X)) ℂ) X
open NeutralReconstructionGroup

def pairedComponent (X Y : C) :
    UnitaryComponents d →* Matrix.unitaryGroup (Fin (d X) × Fin (d Y)) ℂ :=
  unitaryKronecker.comp ((component (d := d) X).prod (component (d := d) Y))

omit [Category.{v} C] [MonoidalCategory C] in
private theorem continuous_pairedComponent (X Y : C) :
    Continuous (pairedComponent (d := d) X Y) :=
  continuous_unitaryKronecker.comp ((continuous_apply X).prodMk (continuous_apply Y))

/-- The tensorator in the independent pair and target bases. -/
def tensoratorMatrix (X Y : C) : Matrix (Fin (d (X ⊗ Y))) (Fin (d X) × Fin (d Y)) ℂ :=
  LinearMap.toMatrix ((B X).tensorProduct (B Y)) (B (X ⊗ Y)) (μ F X Y).hom

/-- The unitary monoidal automorphism group, as a subgroup of the product
of unitary groups. -/
def fibreGroup : Subgroup (UnitaryComponents d) :=
  ((⊥ : Subgroup (Matrix.unitaryGroup (Fin (d (𝟙_ C))) ℂ)).comap (component (𝟙_ C))) ⊓
    (⨅ X : C, ⨅ Y : C, ⨅ f : X ⟶ Y,
      intertwinerSubgroup (component X) (component Y) (physicalMapRead F (B X) (B Y) f)) ⊓
    (⨅ X : C, ⨅ Y : C, intertwinerSubgroup (pairedComponent X Y) (component (X ⊗ Y))
      (tensoratorMatrix F B X Y))

/-- The fibre group is closed. -/
theorem isClosed_fibreGroup : IsClosed (fibreGroup F B : Set (UnitaryComponents d)) := by
  simp only [fibreGroup, Subgroup.coe_inf, Subgroup.coe_iInf, Subgroup.coe_comap, Subgroup.coe_bot]
  refine ((isClosed_singleton.preimage (continuous_apply (𝟙_ C))).inter ?_).inter ?_
  · refine isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_iInter fun f => ?_
    exact isClosed_intertwinerSubgroup _ _ (continuous_apply X) (continuous_apply Y) _
  · refine isClosed_iInter fun X => isClosed_iInter fun Y => ?_
    exact isClosed_intertwinerSubgroup _ _ (continuous_pairedComponent X Y) (continuous_apply (X ⊗ Y)) _

instance : CompactSpace (fibreGroup F B) :=
  isCompact_iff_compactSpace.mp (isClosed_fibreGroup F B).isCompact

example : IsTopologicalGroup (fibreGroup F B) := inferInstance

/-- Evaluation gives a unitary representation on each fibre. -/
def evaluate (X : C) : fibreGroup F B →* Matrix.unitaryGroup (Fin (d X)) ℂ :=
  (component X).comp (fibreGroup F B).subtype

/-- Evaluation is continuous. -/
@[fun_prop]
theorem continuous_evaluate (X : C) : Continuous (evaluate F B X) :=
  (continuous_apply X).comp continuous_subtypeVal

/-- The action on the tensor unit is trivial. -/
theorem evaluate_unit (g : fibreGroup F B) : evaluate F B (𝟙_ C) g = 1 :=
  Subgroup.mem_bot.mp g.property.1.1

/-- A source morphism intertwines the actions on its two fibres. -/
theorem evaluate_natural (g : fibreGroup F B) {X Y : C} (f : X ⟶ Y) :
    (evaluate F B Y g).1 * physicalMapRead F (B X) (B Y) f =
      physicalMapRead F (B X) (B Y) f * (evaluate F B X g).1 := by
  have h := (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp
    (Subgroup.mem_iInf.mp g.property.1.2 X) Y) f)
  exact h

/-- The tensorator identifies the tensor-product action with the
action on the tensor object. -/
theorem evaluate_tensor (g : fibreGroup F B) (X Y : C) :
    (evaluate F B (X ⊗ Y) g).1 * tensoratorMatrix F B X Y =
      tensoratorMatrix F B X Y * ((evaluate F B X g).1 ⊗ₖ (evaluate F B Y g).1) := by
  have h := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp g.property.2 X) Y
  exact h

def matrixToEnd (X : C) : Matrix (Fin (d X)) (Fin (d X)) ℂ ≃* End (F.obj X) :=
  (Matrix.toLinAlgEquiv (B X)).toMulEquiv.trans (ModuleCat.endRingEquiv (F.obj X)).symm.toMulEquiv

def componentIso (X : C) (g : fibreGroup F B) : F.obj X ≅ F.obj X :=
  (Aut.unitsEndEquivAut (F.obj X) (Units.map (matrixToEnd F B X).toMonoidHom
    (Unitary.toUnits (evaluate F B X g)))).asIso

private theorem componentIso_read (X : C) (g : fibreGroup F B) :
    LinearMap.toMatrix (B X) (B X) (componentIso F B X g).hom.hom = (evaluate F B X g).1 := by
  exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv (B X) _

theorem componentIso_natural (g : fibreGroup F B) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ (componentIso F B Y g).hom = (componentIso F B X g).hom ≫ F.map f := by
  apply ModuleCat.hom_ext
  apply (LinearMap.toMatrix (B X) (B Y)).injective
  simp only [ModuleCat.hom_comp, LinearMap.toMatrix_comp (B X) (B Y) (B Y),
    LinearMap.toMatrix_comp (B X) (B X) (B Y), componentIso_read]
  exact evaluate_natural F B g f

theorem componentIso_unit (g : fibreGroup F B) :
    ε F ≫ (componentIso F B (𝟙_ C) g).hom = ε F := by
  suffices (componentIso F B (𝟙_ C) g).hom = 𝟙 _ by rw [this, Category.comp_id]
  apply ModuleCat.hom_ext
  apply (LinearMap.toMatrix (B (𝟙_ C)) (B (𝟙_ C))).injective
  rw [componentIso_read, evaluate_unit, Matrix.UnitaryGroup.one_val]
  exact (LinearMap.toMatrix_id (B (𝟙_ C))).symm

theorem componentIso_tensor (g : fibreGroup F B) (X Y : C) :
    μ F X Y ≫ (componentIso F B (X ⊗ Y) g).hom =
      ((componentIso F B X g).hom ⊗ₘ (componentIso F B Y g).hom) ≫ μ F X Y := by
  let b := (B X).tensorProduct (B Y)
  let c := B (X ⊗ Y)
  apply ModuleCat.hom_ext
  apply (LinearMap.toMatrix b c).injective
  change LinearMap.toMatrix b c ((componentIso F B (X ⊗ Y) g).hom.hom.comp (μ F X Y).hom) =
    LinearMap.toMatrix b c ((μ F X Y).hom.comp
      (TensorProduct.map (componentIso F B X g).hom.hom (componentIso F B Y g).hom.hom))
  rw [LinearMap.toMatrix_comp b c c, LinearMap.toMatrix_comp b b c, componentIso_read,
    TensorProduct.toMatrix_map, componentIso_read, componentIso_read]
  exact evaluate_tensor F B g X Y

/-- A component family in the closed subgroup defines a monoidal
automorphism of the original strong fibre. -/
def toMonoidalAut (g : fibreGroup F B) : Aut (LaxMonoidalFunctor.of F) :=
  .of <| LaxMonoidalFunctor.isoOfComponents (fun X => componentIso F B X g)
    (componentIso_natural F B g) (componentIso_unit F B g) (componentIso_tensor F B g)

/-- The matrix, in the basis `B X`, of the monoidal automorphism of `g` at `X` is the evaluation of
    `g` at `X`. -/
@[simp]
theorem toMonoidalAut_read (g : fibreGroup F B) (X : C) :
    LinearMap.toMatrix (B X) (B X) ((toMonoidalAut F B g).asIso.hom.hom.app X).hom =
      (evaluate F B X g).1 := componentIso_read F B X g

def actionEnd (X : C) : fibreGroup F B →* End (F.obj X) :=
  (matrixToEnd F B X).toMonoidHom.comp ((Matrix.unitaryGroup (Fin (d X)) ℂ).subtype.comp
    (evaluate F B X))

theorem actionEnd_asHom (X : C) (g : fibreGroup F B) :
    (actionEnd F B X g).asHom = (componentIso F B X g).hom := rfl

/-- The canonical functor into representations of the compact group. Its action
on each object is continuous and unitary in the specified coordinates. -/
def representationFunctor : C ⥤ Action (ModuleCat.{0} ℂ) (fibreGroup F B) where
  obj X := ⟨F.obj X, actionEnd F B X⟩
  map f := ⟨F.map f, fun g => (componentIso_natural F B g f).symm⟩
  map_id X := Action.Hom.ext (F.map_id X)
  map_comp f g := Action.Hom.ext (F.map_comp f g)

/-- The representation functor composed with the forgetful functor is the fibre functor. -/
@[simp] theorem representationFunctor_forget :
    representationFunctor F B ⋙ Action.forget (ModuleCat.{0} ℂ) (fibreGroup F B) = F := rfl

instance [F.Faithful] : (representationFunctor F B).Faithful where
  map_injective h := F.map_injective (congrArg Action.Hom.hom h)

def representationUnitIso :
    𝟙_ (Action (ModuleCat.{0} ℂ) (fibreGroup F B)) ≅ (representationFunctor F B).obj (𝟙_ C) :=
  Action.mkIso (Functor.Monoidal.εIso F) fun g => by
    change 𝟙 _ ≫ ε F = ε F ≫ (actionEnd F B (𝟙_ C) g).asHom
    rw [Category.id_comp, actionEnd_asHom]
    exact (componentIso_unit F B g).symm

def representationTensorIso (X Y : C) :
    (representationFunctor F B).obj X ⊗ (representationFunctor F B).obj Y ≅
      (representationFunctor F B).obj (X ⊗ Y) :=
  Action.mkIso (Functor.Monoidal.μIso F X Y) fun g => by
    rw [Action.tensor_ρ]
    change ((actionEnd F B X g).asHom ⊗ₘ (actionEnd F B Y g).asHom) ≫ μ F X Y =
      μ F X Y ≫ (actionEnd F B (X ⊗ Y) g).asHom
    exact (componentIso_tensor F B g X Y).symm

instance : (representationFunctor F B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := representationUnitIso F B
      μIso := representationTensorIso F B
      μIso_hom_natural_left := fun f X => Action.Hom.ext (Functor.LaxMonoidal.μ_natural_left F f X)
      μIso_hom_natural_right := fun X f => Action.Hom.ext (Functor.LaxMonoidal.μ_natural_right F X f)
      associativity := fun X Y Z => by
        apply Action.Hom.ext
        simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom, Action.associator_hom_hom]
        exact Functor.LaxMonoidal.associativity F X Y Z
      left_unitality := fun X => by
        apply Action.Hom.ext
        simp only [Action.comp_hom, Action.whiskerRight_hom, Action.leftUnitor_hom_hom]
        exact Functor.LaxMonoidal.left_unitality F X
      right_unitality := fun X => by
        apply Action.Hom.ext
        simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.rightUnitor_hom_hom]
        exact Functor.LaxMonoidal.right_unitality F X }

/-- The lifted action functor preserves the braiding when the original
fibre does, with the same tensorators. -/
@[instance_reducible]
def representationFunctorBraided [BraidedCategory C]
    (preserves : ∀ X Y : C, μ F X Y ≫ F.map (β_ X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X) : (representationFunctor F B).Braided where
  braided X Y := by
    apply Action.Hom.ext
    simp only [Action.comp_hom, Action.β_hom_hom]
    exact preserves X Y

end SymPlGH.NeutralReconstruction
