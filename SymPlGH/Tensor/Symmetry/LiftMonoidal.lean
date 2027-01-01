module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Lifting a braided monoidal functor into a monoidal full subcategory

A braided monoidal functor whose objects all satisfy a monoidal property lifts to the full
subcategory of that property, with the same tensor comparisons (`liftCoreMonoidal`,
`liftBraided`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory

universe u₁ v₁ u₂ v₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (P : ObjectProperty D) [P.IsMonoidal]

section Mon

variable (G : B ⥤ D) [G.Monoidal] (hG : ∀ b, P (G.obj b))

/-- The tensor structure of the lifted functor. -/
def liftCoreMonoidal : (P.lift G hG).CoreMonoidal where
  εIso := P.fullyFaithfulι.preimageIso (Functor.Monoidal.εIso G)
  μIso X Y := P.fullyFaithfulι.preimageIso (Functor.Monoidal.μIso G X Y)
  μIso_hom_natural_left f X' := by
    apply P.fullyFaithfulι.map_injective
    exact Functor.LaxMonoidal.μ_natural_left G f X'
  μIso_hom_natural_right X' f := by
    apply P.fullyFaithfulι.map_injective
    exact Functor.LaxMonoidal.μ_natural_right G X' f
  associativity X Y Z := by
    apply P.fullyFaithfulι.map_injective
    exact Functor.LaxMonoidal.associativity G X Y Z
  left_unitality X := by
    apply P.fullyFaithfulι.map_injective
    exact Functor.LaxMonoidal.left_unitality G X
  right_unitality X := by
    apply P.fullyFaithfulι.map_injective
    exact Functor.LaxMonoidal.right_unitality G X

/-- The lift of a monoidal functor into a monoidal full subcategory is monoidal. -/
instance liftMonoidal : (P.lift G hG).Monoidal := (liftCoreMonoidal P G hG).toMonoidal

/-- The lifted functor has the tensorator of the functor. -/
theorem lift_μ (X Y : B) :
    P.ι.map (Functor.LaxMonoidal.μ (P.lift G hG) X Y) = Functor.LaxMonoidal.μ G X Y := rfl

/-- The lifted functor has the unit of the functor. -/
theorem lift_ε : P.ι.map (Functor.LaxMonoidal.ε (P.lift G hG)) = Functor.LaxMonoidal.ε G := rfl

/-- The lifted functor has the cotensorator of the functor. -/
theorem lift_δ (X Y : B) :
    P.ι.map (Functor.OplaxMonoidal.δ (P.lift G hG) X Y) = Functor.OplaxMonoidal.δ G X Y := rfl

/-- The lifted functor has the counit of the functor. -/
theorem lift_η : P.ι.map (Functor.OplaxMonoidal.η (P.lift G hG)) = Functor.OplaxMonoidal.η G := rfl

end Mon

section Braided

variable [BraidedCategory B] [BraidedCategory D] (G' : B ⥤ D) [G'.Braided] (hG' : ∀ b, P (G'.obj b))

/-- The lifted functor of a braided functor is braided. -/
instance liftBraided : (P.lift G' hG').Braided where
  braided X Y := by
    apply P.fullyFaithfulι.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact Functor.LaxBraided.braided (F := G') X Y

end Braided

end SymPlGH.Tensor.Symmetry
