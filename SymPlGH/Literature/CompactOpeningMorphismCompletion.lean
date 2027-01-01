module

public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Completing the Hom spaces of a normed dagger category

A bilinear composition extends as a bounded bilinear map. The
associativity and adjoint identities pass to the completion by
density, as does the C⋆-identity on each Hom space.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger

open CategoryTheory UniformSpace Completion ContinuousLinearMap

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- Norms on the Hom spaces of a complex dagger category. -/
structure CStarNorm (d : ComplexDagger C) where
  homNorm : ∀ X Y : C, AddGroupNorm (X ⟶ Y)
  smul_le : ∀ {X Y : C} (r : ℂ) (f : X ⟶ Y), homNorm X Y (r • f) ≤ ‖r‖ * homNorm X Y f
  comp_le : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), homNorm X Z (f ≫ g) ≤ homNorm X Y f * homNorm Y Z g
  adjoint_isometry : ∀ {X Y : C} (f : X ⟶ Y), homNorm Y X (d.adjoint f) = homNorm X Y f
  cstar : ∀ {X Y : C} (f : X ⟶ Y), homNorm X X (f ≫ d.adjoint f) = homNorm X Y f ^ 2

namespace CStarNorm

variable {d : ComplexDagger C} (N : CStarNorm d)

def CompactOpeningMorphismCompletion.completeRight {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : E →L[ℂ] F →L[ℂ] G) : E →L[ℂ] Completion F →L[ℂ] Completion G :=
  let extend : E →ₗ[ℂ] (Completion F →L[ℂ] Completion G) :=
    { toFun := fun x => (f x).completion
      map_add' := by
        intro x x'
        apply ContinuousLinearMap.ext
        intro y
        induction y using Completion.induction_on with
        | hp => apply isClosed_eq <;> fun_prop
        | ih y =>
          simp only [map_add, completion_apply_coe, add_apply, Completion.coe_add]
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro y
        change (f (r • x)).completion y = r • (f x).completion y
        induction y using Completion.induction_on with
        | hp =>
          exact isClosed_eq (f (r • x)).completion.continuous ((f x).completion.continuous.const_smul r)
        | ih y =>
          rw [map_smul, completion_apply_coe, completion_apply_coe, smul_apply, Completion.coe_smul] }
  extend.mkContinuous ‖f‖ (fun x => by
    change ‖(f x).completion‖ ≤ ‖f‖ * ‖x‖
    calc
      ‖(f x).completion‖ ≤ ‖f x‖ := by
        apply opNorm_le_bound _ (norm_nonneg _)
        intro y
        induction y using Completion.induction_on with
        | hp => exact isClosed_le ((f x).completion.continuous.norm) (continuous_norm.const_mul ‖f x‖)
        | ih y => simpa only [completion_apply_coe, Completion.norm_coe] using le_opNorm (f x) y
      _ ≤ _ := le_opNorm f x)
open CompactOpeningMorphismCompletion

def extendBilinear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : E →L[ℂ] F →L[ℂ] G) : Completion E →L[ℂ] Completion F →L[ℂ] Completion G :=
  (completeRight f).fromCompletion

private theorem extendBilinear_coe {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : E →L[ℂ] F →L[ℂ] G) (x : E) (y : F) : extendBilinear f x y = (f x y : Completion G) := by
  rw [extendBilinear, fromCompletion_apply_coe]
  exact completion_apply_coe (f x) y

/-- An algebraic Hom with the chosen C⋆ norm. -/
@[nolint unusedArguments]
def AlgebraicHom (_ : CStarNorm d) (X Y : C) := X ⟶ Y

instance (X Y : C) : NormedAddCommGroup (N.AlgebraicHom X Y) := (N.homNorm X Y).toNormedAddCommGroup

instance (X Y : C) : NormedSpace ℂ (N.AlgebraicHom X Y) where
  toModule := inferInstanceAs (Module ℂ (X ⟶ Y))
  norm_smul_le r f := N.smul_le r f

variable {X Y Z W : C}

theorem norm_algebraicHom (f : N.AlgebraicHom X Y) : ‖f‖ = N.homNorm X Y f := rfl

/-- Embed an algebraic arrow in the completion. -/
def embed (f : X ⟶ Y) : Completion (N.AlgebraicHom X Y) :=
  Completion.coe' (α := N.AlgebraicHom X Y) f

/-- The norm of an embedded morphism is its hom norm. -/
@[simp]
theorem norm_embed (f : X ⟶ Y) : ‖N.embed f‖ = N.homNorm X Y f :=
  Completion.norm_coe (show N.AlgebraicHom X Y from f)

def algebraicComp : N.AlgebraicHom X Y →L[ℂ] N.AlgebraicHom Y Z →L[ℂ] N.AlgebraicHom X Z :=
  (LinearMap.mk₂ ℂ (fun f g => (show X ⟶ Y from f) ≫ (show Y ⟶ Z from g))
    (fun f g h => Preadditive.add_comp _ _ _ _ _ _)
    (fun r f g => Linear.smul_comp X Y Z r f g)
    (fun f g h => Preadditive.comp_add _ _ _ _ _ _)
    (fun r f g => Linear.comp_smul X Y Z f r g)).mkContinuous₂ 1 (fun f g => by
      change ‖(show N.AlgebraicHom X Z from f ≫ g)‖ ≤ 1 * ‖f‖ * ‖g‖
      rw [one_mul, norm_algebraicHom, norm_algebraicHom, norm_algebraicHom]
      exact N.comp_le f g)

/-- Bounded bilinear composition on the completed Hom spaces. -/
def completedComp : Completion (N.AlgebraicHom X Y) →L[ℂ]
    Completion (N.AlgebraicHom Y Z) →L[ℂ] Completion (N.AlgebraicHom X Z) :=
  extendBilinear (N.algebraicComp)

/-- The completed composition extends the composition of morphisms. -/
@[simp]
theorem completedComp_embed (f : X ⟶ Y) (g : Y ⟶ Z) :
    N.completedComp (N.embed f) (N.embed g) = N.embed (f ≫ g) :=
  extendBilinear_coe _ (show N.AlgebraicHom X Y from f) (show N.AlgebraicHom Y Z from g)

/-- The completed composition is submultiplicative. -/
theorem norm_completedComp_le (f : Completion (N.AlgebraicHom X Y)) (g : Completion (N.AlgebraicHom Y Z)) :
    ‖N.completedComp f g‖ ≤ ‖f‖ * ‖g‖ := by
  induction f, g using Completion.induction_on₂ with
  | hp => apply isClosed_le <;> fun_prop
  | ih f g =>
    change X ⟶ Y at f
    change Y ⟶ Z at g
    change ‖N.completedComp (N.embed f) (N.embed g)‖ ≤ ‖N.embed f‖ * ‖N.embed g‖
    simp only [completedComp_embed, norm_embed]
    exact N.comp_le f g

theorem completedComp_id_left (f : Completion (N.AlgebraicHom X Y)) :
    N.completedComp (N.embed (𝟙 X)) f = f := by
  induction f using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih f =>
    change X ⟶ Y at f
    change N.completedComp (N.embed (𝟙 X)) (N.embed f) = N.embed f
    rw [completedComp_embed, Category.id_comp]

theorem completedComp_id_right (f : Completion (N.AlgebraicHom X Y)) :
    N.completedComp f (N.embed (𝟙 Y)) = f := by
  induction f using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih f =>
    change X ⟶ Y at f
    change N.completedComp (N.embed f) (N.embed (𝟙 Y)) = N.embed f
    rw [completedComp_embed, Category.comp_id]

theorem completedComp_assoc (f : Completion (N.AlgebraicHom W X))
    (g : Completion (N.AlgebraicHom X Y)) (h : Completion (N.AlgebraicHom Y Z)) :
    N.completedComp (N.completedComp f g) h = N.completedComp f (N.completedComp g h) := by
  induction f, g, h using Completion.induction_on₃ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih f g h =>
    change W ⟶ X at f
    change X ⟶ Y at g
    change Y ⟶ Z at h
    change N.completedComp (N.completedComp (N.embed f) (N.embed g)) (N.embed h) =
      N.completedComp (N.embed f) (N.completedComp (N.embed g) (N.embed h))
    simp only [completedComp_embed, Category.assoc]

/-- The same objects with their Hom spaces completed in the supplied norm. -/
@[nolint unusedArguments]
def Completed (_ : CStarNorm d) := C

instance : Category (N.Completed) where
  Hom X Y := Completion (N.AlgebraicHom (show C from X) (show C from Y))
  id X := N.embed (𝟙 (show C from X))
  comp f g := N.completedComp f g
  id_comp f := N.completedComp_id_left f
  comp_id f := N.completedComp_id_right f
  assoc f g h := N.completedComp_assoc f g h

instance : Preadditive (N.Completed) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Completion (N.AlgebraicHom (show C from X) (show C from Y))))
  add_comp X Y Z f g h := by
    let x : C := X
    let y : C := Y
    let z : C := Z
    let f' : Completion (N.AlgebraicHom x y) := f
    let g' : Completion (N.AlgebraicHom x y) := g
    let h' : Completion (N.AlgebraicHom y z) := h
    exact congrArg (fun k : Completion (N.AlgebraicHom y z) →L[ℂ] Completion (N.AlgebraicHom x z) => k h')
      (map_add N.completedComp f' g')
  comp_add X Y Z f g h := by
    let x : C := X
    let y : C := Y
    let z : C := Z
    let f' : Completion (N.AlgebraicHom x y) := f
    let g' : Completion (N.AlgebraicHom y z) := g
    let h' : Completion (N.AlgebraicHom y z) := h
    exact map_add (N.completedComp f') g' h'

instance : Linear ℂ (N.Completed) where
  homModule X Y := inferInstanceAs (Module ℂ (Completion (N.AlgebraicHom (show C from X) (show C from Y))))
  smul_comp X Y Z r f g := by
    let x : C := X
    let y : C := Y
    let z : C := Z
    let f' : Completion (N.AlgebraicHom x y) := f
    let g' : Completion (N.AlgebraicHom y z) := g
    exact congrArg (fun k : Completion (N.AlgebraicHom y z) →L[ℂ] Completion (N.AlgebraicHom x z) => k g')
      (map_smul N.completedComp r f')
  comp_smul X Y Z f r g := by
    let x : C := X
    let y : C := Y
    let z : C := Z
    let f' : Completion (N.AlgebraicHom x y) := f
    let g' : Completion (N.AlgebraicHom y z) := g
    exact map_smul (N.completedComp f') r g'

instance (X Y : N.Completed) : NormedAddCommGroup (X ⟶ Y) :=
  inferInstanceAs (NormedAddCommGroup (Completion (N.AlgebraicHom (show C from X) (show C from Y))))

instance (X Y : N.Completed) : NormedSpace ℂ (X ⟶ Y) :=
  inferInstanceAs (NormedSpace ℂ (Completion (N.AlgebraicHom (show C from X) (show C from Y))))

instance (X Y : N.Completed) : CompleteSpace (X ⟶ Y) :=
  inferInstanceAs (CompleteSpace (Completion (N.AlgebraicHom (show C from X) (show C from Y))))

/-- Precomposition is continuous on the completed category. -/
theorem continuous_precomp {X Y Z : N.Completed} (f : X ⟶ Y) :
    Continuous (fun g : Y ⟶ Z => f ≫ g) := by
  let x : C := X
  let y : C := Y
  let z : C := Z
  exact (N.completedComp (X := x) (Y := y) (Z := z) f).continuous

/-- Postcomposition is continuous on the completed category. -/
theorem continuous_postcomp {X Y Z : N.Completed} (g : Y ⟶ Z) :
    Continuous (fun f : X ⟶ Y => f ≫ g) := by
  let x : C := X
  let y : C := Y
  let z : C := Z
  exact (N.completedComp (X := x) (Y := y) (Z := z)).continuous.clm_apply continuous_const

/-- The source functor into the complete Hom spaces. -/
def toCompleted : C ⥤ N.Completed where
  obj X := X
  map f := N.embed f
  map_id _ := rfl
  map_comp f g := (N.completedComp_embed f g).symm

instance : N.toCompleted.Faithful where
  map_injective {X Y} := by
    intro f g h
    exact Completion.coe_injective (N.AlgebraicHom X Y) (show N.embed f = N.embed g from h)

instance : N.toCompleted.Additive where
  map_add {X Y} f g :=
    Completion.coe_add (show N.AlgebraicHom X Y from f) (show N.AlgebraicHom X Y from g)

instance : N.toCompleted.Linear ℂ where
  map_smul {X Y} f r :=
    Completion.coe_smul r (show N.AlgebraicHom X Y from f)

/-- The extended adjoint is again conjugate-linear. -/
def completedAdjoint : Completion (N.AlgebraicHom X Y) →SL[starRingEnd ℂ] Completion (N.AlgebraicHom Y X) :=
  ((show N.AlgebraicHom X Y →ₛₗ[starRingEnd ℂ] N.AlgebraicHom Y X from d.adjoint).mkContinuous 1
    (fun f => by rw [one_mul]; exact (N.adjoint_isometry f).le)).completion

/-- The completed adjoint extends the adjoint of morphisms. -/
@[simp]
theorem completedAdjoint_embed (f : X ⟶ Y) : N.completedAdjoint (N.embed f) = N.embed (d.adjoint f) :=
  completion_apply_coe _ (show N.AlgebraicHom X Y from f)

theorem completedAdjoint_involution (f : Completion (N.AlgebraicHom X Y)) :
    N.completedAdjoint (N.completedAdjoint f) = f := by
  induction f using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih f =>
    change X ⟶ Y at f
    change N.completedAdjoint (N.completedAdjoint (N.embed f)) = N.embed f
    simp only [completedAdjoint_embed, d.adjoint_adjoint]

theorem completedAdjoint_comp (f : Completion (N.AlgebraicHom X Y)) (g : Completion (N.AlgebraicHom Y Z)) :
    N.completedAdjoint (N.completedComp f g) = N.completedComp (N.completedAdjoint g) (N.completedAdjoint f) := by
  induction f, g using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih f g =>
    change X ⟶ Y at f
    change Y ⟶ Z at g
    change N.completedAdjoint (N.completedComp (N.embed f) (N.embed g)) =
      N.completedComp (N.completedAdjoint (N.embed g)) (N.completedAdjoint (N.embed f))
    simp only [completedComp_embed, completedAdjoint_embed, d.adjoint_comp]

/-- The dagger on the category with completed Hom spaces. -/
def dagger : ComplexDagger N.Completed where
  adjoint {X Y} := (N.completedAdjoint (X := (show C from X)) (Y := (show C from Y))).toLinearMap
  adjoint_adjoint f := N.completedAdjoint_involution f
  adjoint_comp f g := N.completedAdjoint_comp f g
  adjoint_id X := by
    let x : C := X
    change N.completedAdjoint (N.embed (𝟙 x)) = N.embed (𝟙 x)
    simp only [completedAdjoint_embed, d.adjoint_id]

/-- The completed adjoint preserves norms. -/
theorem norm_completedAdjoint (f : Completion (N.AlgebraicHom X Y)) : ‖N.completedAdjoint f‖ = ‖f‖ := by
  induction f using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih f =>
    change X ⟶ Y at f
    change ‖N.completedAdjoint (N.embed f)‖ = ‖N.embed f‖
    simpa only [completedAdjoint_embed, norm_embed] using N.adjoint_isometry f

/-- The completed morphism spaces satisfy the C*-identity `‖f f*‖ = ‖f‖²`. -/
theorem completed_cstar (f : Completion (N.AlgebraicHom X Y)) :
    ‖N.completedComp f (N.completedAdjoint f)‖ = ‖f‖ ^ 2 := by
  induction f using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih f =>
    change X ⟶ Y at f
    change ‖N.completedComp (N.embed f) (N.completedAdjoint (N.embed f))‖ = ‖N.embed f‖ ^ 2
    simpa only [completedAdjoint_embed, completedComp_embed, norm_embed] using N.cstar f

end CStarNorm

end SymPlGH.ComplexDagger
