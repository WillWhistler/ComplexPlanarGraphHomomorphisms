module

public import SymPlGH.Literature.CompactOpeningCoend
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Finite Hom spaces of an opening with a generating fibre vector

See Theorem 13.16. If every fibre vector of every sector is the image of one
fixed vector `b` of one sector `B`, every arrow of the opening is read from `B` and `b`: the pure
arrow `of A s (F f b)` is `of B ((I f ▷ X) ≫ s) b` by the balance relation. So the opened Hom space
is the image of the linear map `s ↦ of B s b` (`ofGenerator`), and it is finite-dimensional when
the coefficient space `I B ⊗ X ⟶ Y` is (`finiteDimensional_hom_of_generator`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] {I : S ⥤ C} {F : S ⥤ ModuleCat.{0} ℂ} {X Y : C}

/-- The arrows read from one sector and one fibre vector. -/
def ofGenerator (B : S) (b : F.obj B) : (I.obj B ⊗ X ⟶ Y) →ₗ[ℂ] Hom I F X Y where
  toFun s := of B s b
  map_add' s t := of_add_left B s t b
  map_smul' c s := of_smul_left B c s b

/-- **Every arrow is read from a generating fibre vector.** -/
theorem ofGenerator_surjective (B : S) (b : F.obj B)
    (gen : ∀ (A : S) (x : F.obj A), ∃ f : B ⟶ A, F.map f b = x) :
    Function.Surjective (ofGenerator (I := I) (X := X) (Y := Y) B b) := by
  intro f
  refine hom_induction (P := fun f => f ∈ LinearMap.range (ofGenerator (I := I) B b)) f ?_ ?_ ?_
  · exact Submodule.zero_mem _
  · intro f g hf hg
    exact Submodule.add_mem _ hf hg
  · intro A s x
    obtain ⟨a, rfl⟩ := gen A x
    exact ⟨(I.map a ▷ X) ≫ s, of_balance a s b⟩

/-- **The opened Hom space is finite-dimensional** when the coefficients from a generating sector
are. -/
theorem finiteDimensional_hom_of_generator (B : S) (b : F.obj B)
    (gen : ∀ (A : S) (x : F.obj A), ∃ f : B ⟶ A, F.map f b = x)
    [FiniteDimensional ℂ (I.obj B ⊗ X ⟶ Y)] : FiniteDimensional ℂ (Hom I F X Y) :=
  Module.Finite.of_surjective _ (ofGenerator_surjective (I := I) (X := X) (Y := Y) B b gen)

end SymPlGH.CompactOpening
