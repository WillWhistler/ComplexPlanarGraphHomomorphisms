module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
public import Mathlib.CategoryTheory.Preadditive.Opposite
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Generalized inverses and abelian idempotent completions

For a morphism `f` with `f ≫ g ≫ f = f`, the complement of
`f ≫ g` splits off its kernel. The dual statement gives its cokernel.
For monomorphisms and epimorphisms the opposite complement gives
normality. Thus the idempotent completion of a preadditive category
with finite biproducts and generalized inverses is abelian.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Preadditive

variable {C : Type*} [Category C] [Preadditive C]

/-- The complementary idempotent of a generalized inverse splits as
a kernel inclusion and its retraction. -/
theorem exists_splitKernel_of_generalizedInverse [IsIdempotentComplete C]
    {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) (inverse : f ≫ g ≫ f = f) :
    ∃ (K : C) (i : K ⟶ X) (retract : X ⟶ K),
      i ≫ retract = 𝟙 K ∧
      ∃ (zero : i ≫ f = 0), Nonempty (IsLimit (KernelFork.ofι i zero)) := by
  have idem : (f ≫ g) ≫ (f ≫ g) = f ≫ g := by
    simpa only [Category.assoc] using congrArg (fun u : X ⟶ Y => u ≫ g) inverse
  let p : X ⟶ X := 𝟙 X - f ≫ g
  obtain ⟨K, i, retract, id, reads⟩ :=
    IsIdempotentComplete.idempotents_split X p (Idempotents.idem_of_id_sub_idem (f ≫ g) idem)
  have killed : p ≫ f = 0 := by
    simp only [p, sub_comp, Category.id_comp, Category.assoc, inverse, sub_self]
  have zero : i ≫ f = 0 := by
    have fixed : i ≫ p = i := by rw [← reads, ← Category.assoc, id, Category.id_comp]
    rw [← fixed, Category.assoc, killed, comp_zero]
  let : IsSplitMono i := ⟨⟨⟨retract, id⟩⟩⟩
  refine ⟨K, i, retract, id, zero, ⟨KernelFork.IsLimit.ofι' i zero ?_⟩⟩
  intro W k annihilates
  refine ⟨k ≫ retract, ?_⟩
  rw [Category.assoc, reads]
  simp only [p, comp_sub, Category.comp_id, ← Category.assoc, annihilates, zero_comp, sub_zero]

theorem normalMono_of_generalizedInverse
    {X Y : C} (f : X ⟶ Y) [Mono f] (g : Y ⟶ X) (inverse : f ≫ g ≫ f = f) :
    Nonempty (NormalMono f) := by
  let p : Y ⟶ Y := 𝟙 Y - g ≫ f
  have zero : f ≫ p = 0 := by simp only [p, comp_sub, Category.comp_id, inverse, sub_self]
  refine ⟨⟨Y, p, zero, KernelFork.IsLimit.ofι' f zero ?_⟩⟩
  intro _ k annihilates
  refine ⟨k ≫ g, ?_⟩
  rw [show p = 𝟙 Y - (g ≫ f) from rfl, comp_sub, Category.comp_id, sub_eq_zero] at annihilates
  simpa only [Category.assoc] using annihilates.symm

theorem normalEpi_of_generalizedInverse
    {X Y : C} (f : X ⟶ Y) [Epi f] (g : Y ⟶ X) (inverse : f ≫ g ≫ f = f) :
    Nonempty (NormalEpi f) := by
  let p : X ⟶ X := 𝟙 X - f ≫ g
  have zero : p ≫ f = 0 := by
    simp only [p, sub_comp, Category.id_comp, Category.assoc, inverse, sub_self]
  refine ⟨⟨X, p, zero, CokernelCofork.IsColimit.ofπ' f zero ?_⟩⟩
  intro _ k annihilates
  refine ⟨g ≫ k, ?_⟩
  rw [show p = 𝟙 X - (f ≫ g) from rfl, sub_comp, Category.id_comp, sub_eq_zero] at annihilates
  simpa only [Category.assoc] using annihilates.symm

/-- A preadditive category with finite products, split idempotents,
and a generalized inverse for each morphism is abelian. -/
@[instance_reducible]
def abelianOfGeneralizedInverses
    (C : Type*) [Category C] [Preadditive C] [HasFiniteProducts C] [IsIdempotentComplete C]
    (generalizedInverse : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) :
    Abelian C := by
  let : HasKernels C := ⟨fun f => by
    obtain ⟨g, inverse⟩ := generalizedInverse f
    obtain ⟨K, i, _, _, zero, ⟨limit⟩⟩ := exists_splitKernel_of_generalizedInverse f g inverse
    exact ⟨⟨KernelFork.ofι i zero, limit⟩⟩⟩
  let : HasCokernels C := ⟨fun f => by
    let : IsIdempotentComplete Cᵒᵖ := (Idempotents.isIdempotentComplete_iff_opposite (C := C)).mpr inferInstance
    obtain ⟨g, inverse⟩ := generalizedInverse f
    have inverseOp : f.op ≫ g.op ≫ f.op = f.op := by
      simpa only [op_comp, Category.assoc] using congrArg Quiver.Hom.op inverse
    obtain ⟨K, i, _, _, zero, ⟨limit⟩⟩ :=
      exists_splitKernel_of_generalizedInverse f.op g.op inverseOp
    exact ⟨⟨_, KernelFork.IsLimit.ofιUnop i zero limit⟩⟩⟩
  let : IsNormalMonoCategory C := ⟨fun f => by
    obtain ⟨g, inverse⟩ := generalizedInverse f
    exact normalMono_of_generalizedInverse f g inverse⟩
  let : IsNormalEpiCategory C := ⟨fun f => by
    obtain ⟨g, inverse⟩ := generalizedInverse f
    exact normalEpi_of_generalizedInverse f g inverse⟩
  exact {}

/-- The generalized inverse of an underlying morphism restricts to the
two prescribed idempotent summands. -/
theorem karoubi_generalizedInverse (C : Type*) [Category C]
    (generalizedInverse : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {X Y : Idempotents.Karoubi C} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨g, inverse⟩ := generalizedInverse f.f
  let capped : Y ⟶ X :=
    ⟨Y.p ≫ g ≫ X.p, by
      simp only [Category.assoc]
      rw [X.idem, ← Category.assoc Y.p Y.p, Y.idem]⟩
  refine ⟨capped, Idempotents.Karoubi.hom_ext _ _ ?_⟩
  change f.f ≫ (Y.p ≫ g ≫ X.p) ≫ f.f = f.f
  simp only [Category.assoc, Idempotents.Karoubi.comp_p_assoc,
    Idempotents.Karoubi.p_comp, inverse]

/-- Generalized inverses survive taking corners in the Karoubi
envelope. With finite biproducts this gives an abelian category. -/
@[instance_reducible]
def karoubiAbelianOfGeneralizedInverses
    (C : Type*) [Category C] [Preadditive C] [HasFiniteBiproducts C]
    (generalizedInverse : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) :
    Abelian (Idempotents.Karoubi C) :=
  abelianOfGeneralizedInverses (Idempotents.Karoubi C) (karoubi_generalizedInverse C generalizedInverse)

end SymPlGH
