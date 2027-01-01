module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Limits.Shapes.Equivalence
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
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# A small category of finite matrix sums

A finite sum is represented by a natural number of summands and an
ordered family of objects on that many slots. The matrices of
morphisms, with their finite-sum composition, come from `Mat_`.
Numbering its index types does not change the additive category.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

variable (C : Type) [SmallCategory C] [Preadditive C]

/-- Interpret an ordered family as an object of the matrix category. -/
def numberedMat (X : Σ n : ℕ, Fin n → C) : Mat_ C :=
  ⟨Fin X.1, X.2⟩

/-- Finite matrix sums with small object and morphism universes. -/
abbrev NumberedMatrixSum := InducedCategory (Mat_ C) (numberedMat C)

namespace NumberedMatrixSum

variable {C}

/-- The number of summands in the ordered family. -/
def size (X : NumberedMatrixSum C) : ℕ := (X : Σ n : ℕ, Fin n → C).1

/-- The object at a specified position of the ordered family. -/
def summand (X : NumberedMatrixSum C) (i : Fin X.size) : C :=
  (X : Σ n : ℕ, Fin n → C).2 i

/-- The formal sum over a numbered family. -/
def ofFamily {n : ℕ} (X : Fin n → C) : NumberedMatrixSum C := ⟨n, X⟩

/-- The single-summand inclusion. -/
def single (X : C) : NumberedMatrixSum C := ofFamily (fun _ : Fin 1 => X)

private def enumerated (X : Mat_ C) : NumberedMatrixSum C :=
  ofFamily (X.X ∘ (Fintype.equivFin X.ι).symm)

theorem numberedMat_essSurj :
    (inducedFunctor (numberedMat C)).EssSurj := by
  constructor
  intro X
  let Y := enumerated X
  refine ⟨Y, ⟨Mat_.isoBiproductEmbedding (numberedMat C Y) ≪≫ ?_ ≪≫
    (Mat_.isoBiproductEmbedding X).symm⟩⟩
  exact biproduct.whiskerEquiv
    (f := (Mat_.embedding C).obj ∘ (numberedMat C Y).X)
    (g := (Mat_.embedding C).obj ∘ X.X)
    (Fintype.equivFin X.ι).symm (fun _ => Iso.refl _)

/-- Numbering the summands gives a category equivalent to the full
matrix sum category. -/
def equivalence : NumberedMatrixSum C ≌ Mat_ C :=
  let F := inducedFunctor (numberedMat C)
  letI : F.IsEquivalence := { essSurj := numberedMat_essSurj }
  F.asEquivalence

instance : HasFiniteBiproducts (NumberedMatrixSum C) := by
  let F := (equivalence (C := C)).functor
  let : HasFiniteProducts (NumberedMatrixSum C) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- Read one block in input and output summand order. -/
def entry {X Y : NumberedMatrixSum C} (f : X ⟶ Y) (i : Fin X.size) (j : Fin Y.size) :
    X.summand i ⟶ Y.summand j :=
  f.hom i j

/-- Form a morphism from its supplied well-typed blocks. -/
def ofEntries {X Y : NumberedMatrixSum C}
    (f : ∀ (i : Fin X.size) (j : Fin Y.size), X.summand i ⟶ Y.summand j) : X ⟶ Y :=
  InducedCategory.homMk f

/-- The entries of the morphism built from entries `f` are `f i j`. -/
@[simp]
theorem entry_ofEntries {X Y : NumberedMatrixSum C}
    (f : ∀ (i : Fin X.size) (j : Fin Y.size), X.summand i ⟶ Y.summand j)
    (i : Fin X.size) (j : Fin Y.size) : entry (ofEntries f) i j = f i j :=
  rfl

/-- Two morphisms of numbered matrix sums with the same entries are equal. -/
theorem hom_ext {X Y : NumberedMatrixSum C} {f g : X ⟶ Y}
    (same : ∀ i j, entry f i j = entry g i j) : f = g :=
  InducedCategory.hom_ext (Mat_.hom_ext _ _ same)

/-- The diagonal entries of an identity morphism are identities. -/
@[simp]
theorem entry_id_self (X : NumberedMatrixSum C) (i : Fin X.size) :
    entry (𝟙 X) i i = 𝟙 (X.summand i) :=
  Mat_.id_apply_self (numberedMat C X) i

/-- The off-diagonal entries of an identity morphism are zero. -/
theorem entry_id_of_ne (X : NumberedMatrixSum C) {i j : Fin X.size} (distinct : i ≠ j) :
    entry (𝟙 X) i j = 0 :=
  Mat_.id_apply_of_ne (numberedMat C X) i j distinct

/-- The entries of a composite are sums of products of entries. -/
@[simp]
theorem entry_comp {X Y Z : NumberedMatrixSum C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : Fin X.size) (k : Fin Z.size) :
    entry (f ≫ g) i k = ∑ j : Fin Y.size, entry f i j ≫ entry g j k :=
  rfl

/-- The entries of a sum of morphisms are the sums of the entries. -/
@[simp]
theorem entry_add {X Y : NumberedMatrixSum C} (f g : X ⟶ Y)
    (i : Fin X.size) (j : Fin Y.size) : entry (f + g) i j = entry f i j + entry g i j :=
  rfl

section Linear

variable (R : Type*) [Semiring R] [Linear R C]

@[implicit_reducible]
def linearMat : Linear R (Mat_ C) where
  homModule X Y := inferInstanceAs (Module R (∀ (i : X.ι) (j : Y.ι), X.X i ⟶ Y.X j))
  smul_comp X Y Z r f g := Mat_.hom_ext _ _ fun i j => by
    change (∑ k : Y.ι, (r • f i k) ≫ g k j) = r • ∑ k : Y.ι, f i k ≫ g k j
    simp only [Linear.smul_comp, Finset.smul_sum]
  comp_smul X Y Z f r g := Mat_.hom_ext _ _ fun i j => by
    change (∑ k : Y.ι, f i k ≫ (r • g k j)) = r • ∑ k : Y.ι, f i k ≫ g k j
    simp only [Linear.comp_smul, Finset.smul_sum]

instance : Linear R (NumberedMatrixSum C) :=
  letI := linearMat (C := C) R
  Linear.inducedCategory (numberedMat C)

/-- The entries of `r • f` are `r` times the entries of `f`. -/
@[simp]
theorem entry_smul {X Y : NumberedMatrixSum C} (r : R) (f : X ⟶ Y)
    (i : Fin X.size) (j : Fin Y.size) : entry (r • f) i j = r • entry f i j :=
  rfl

end Linear

end NumberedMatrixSum

end SymPlGH
