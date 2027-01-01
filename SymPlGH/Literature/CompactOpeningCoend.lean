module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Linear coend for the compact opening

For a sector functor `I` and its fibre `F`, an arrow from `X` to `Y` is a
finite linear combination of pairs consisting of a map `I(A) ⊗ X ⟶ Y`
and a fibre vector at `A`, balanced over the morphisms of the sector category.
The balancing uses the maps in that category. It applies to central images
whose ambient hom spaces may be larger.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical DirectSum TensorProduct

universe uS vS uC vC uF uM

variable {S : Type uS} [Category.{vS} S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C]
variable (I : S ⥤ C) (F : S ⥤ ModuleCat.{uF} ℂ) (X Y : C)

/-- The free direct sum of the coefficient spaces. -/
abbrev Terms := ⨁ A : S, (I.obj A ⊗ X ⟶ Y) ⊗[ℂ] (F.obj A)

/-- A pure tensor in the summand indexed by a sector object. -/
noncomputable def term (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    Terms I F X Y :=
  DirectSum.lof ℂ S _ A (s ⊗ₜ[ℂ] x)

/-- The dinaturality relations, with source-category intertwiners. -/
noncomputable def relations : Submodule ℂ (Terms I F X Y) :=
  Submodule.span ℂ {t | ∃ (A B : S) (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) (x : F.obj A),
    t = term I F X Y A ((I.map a ▷ X) ≫ s) x - term I F X Y B s (F.map a x)}

/-- The morphism space of the linear coend. -/
abbrev Hom := Terms I F X Y ⧸ relations I F X Y

variable {I F X Y}

/-- The arrow read of a sector coefficient and a fibre vector. -/
noncomputable def of (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) : Hom I F X Y :=
  Submodule.Quotient.mk (term I F X Y A s x)

/-- A pure coend arrow with zero source map is zero. -/
@[simp]
theorem of_zero_left (A : S) (x : F.obj A) : of (I := I) (F := F) (X := X) (Y := Y) A 0 x = 0 := by
  simp [of, term]

/-- A pure coend arrow with zero fibre vector is zero. -/
@[simp]
theorem of_zero_right (A : S) (s : I.obj A ⊗ X ⟶ Y) : of (F := F) A s 0 = 0 := by
  simp [of, term]

/-- Pure coend arrows are additive in the source map. -/
theorem of_add_left (A : S) (s t : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    of A (s + t) x = of A s x + of A t x := by
  simp [of, term, TensorProduct.add_tmul]

/-- Pure coend arrows are additive in the fibre vector. -/
theorem of_add_right (A : S) (s : I.obj A ⊗ X ⟶ Y) (x y : F.obj A) :
    of A s (x + y) = of A s x + of A s y := by
  simp [of, term, TensorProduct.tmul_add]

/-- Pure coend arrows are linear in the source map. -/
theorem of_smul_left (A : S) (c : ℂ) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    of A (c • s) x = c • of A s x := by
  simp [of, term, ← TensorProduct.smul_tmul']

/-- Pure coend arrows are linear in the fibre vector. -/
theorem of_smul_right (A : S) (c : ℂ) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    of A s (c • x) = c • of A s x := by
  simp [of, term, TensorProduct.tmul_smul]

/-- Pure coend arrows satisfy the coend balance relation along sector morphisms. -/
theorem of_balance {A B : S} (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) (x : F.obj A) :
    of A ((I.map a ▷ X) ≫ s) x = of B s (F.map a x) := by
  apply (Submodule.Quotient.eq (relations I F X Y)).mpr
  exact Submodule.subset_span ⟨A, B, a, s, x, rfl⟩

/-- Induction on a coend arrow by linear combinations of pure coefficients. -/
@[elab_as_elim]
theorem hom_induction {P : Hom I F X Y → Prop} (f : Hom I F X Y)
    (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g))
    (pure : ∀ (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A), P (of A s x)) : P f := by
  classical
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (relations I F X Y) f
  induction a using DirectSum.induction_on with
  | zero => exact zero
  | add a b ha hb => simpa only [Submodule.Quotient.mk_add] using add _ _ ha hb
  | of A a =>
    change P (Submodule.Quotient.mk (DirectSum.lof ℂ S _ A a))
    induction a using TensorProduct.inductionOn with
    | tmul s x => exact pure A s x
    | add a b ha hb => simpa only [map_add, Submodule.Quotient.mk_add] using add _ _ ha hb

section Universal

variable {M : Type uM} [AddCommGroup M] [Module ℂ M]

/-- Extend a balanced bilinear family to the coend. -/
noncomputable def lift
    (h : ∀ A : S, (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ] (F.obj A) →ₗ[ℂ] M)
    (balance : ∀ {A B : S} (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) (x : F.obj A),
      h A ((I.map a ▷ X) ≫ s) x = h B s (F.map a x)) : Hom I F X Y →ₗ[ℂ] M :=
  (relations I F X Y).liftQ (DirectSum.toModule ℂ S M fun A => TensorProduct.lift (h A)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, B, a, s, x, rfl⟩
    simp [term, balance a s x])

/-- The lift of a balanced family of bilinear maps sends a pure arrow to the value of the family. -/
@[simp]
theorem lift_of
    (h : ∀ A : S, (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ] (F.obj A) →ₗ[ℂ] M)
    (balance : ∀ {A B : S} (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) (x : F.obj A),
      h A ((I.map a ▷ X) ≫ s) x = h B s (F.map a x))
    (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    lift h balance (of A s x) = h A s x := by
  change (DirectSum.toModule ℂ S M fun B => TensorProduct.lift (h B)) (term I F X Y A s x) = _
  simp [term]

/-- Two linear maps out of the coend that agree on pure arrows are equal. -/
theorem lift_unique {l l' : Hom I F X Y →ₗ[ℂ] M}
    (h : ∀ (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A), l (of A s x) = l' (of A s x)) :
    l = l' := by
  apply LinearMap.ext
  intro f
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | pure A s x => exact h A s x

end Universal

end SymPlGH.CompactOpening
