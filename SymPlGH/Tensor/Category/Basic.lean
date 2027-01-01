module

public import SymPlGH.Tensor.Category.MathlibDeps

/-!
# Subquotients, length, scalar units, tensor powers and growth

The predicates on a monoidal category that the tensor-power arguments use: subquotients, bounded
composition length, scalar endomorphisms of the unit, iterated and mixed tensor powers, finite
⊗-generation and moderate growth of the length of tensor powers.
-/

@[expose] public section

namespace SymPlGH

/-! ## The vocabulary of tensor categories

Subquotients and bounded composition length, scalar unit endomorphisms,
iterated and mixed tensor powers, finite ⊗-generation, and moderate growth:
the predicates in which Deligne's hypothesis list (Catégories tensorielles,
Théorème 0.6) is phrased. -/

section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section

variable {C : Type u}

/-- **`Y` is a subquotient of `Z`**: a quotient of a subobject of
`Z`.  This is the relation Deligne's tensor-generation hypothesis is
stated with. -/
def IsSubquotientOf [Category.{v} C]
    (Y Z : C) : Prop :=
  ∃ (S : C) (i : S ⟶ Z) (p : S ⟶ Y), Mono i ∧ Epi p

/-- A retract is in particular a subquotient: a splitting makes the
inclusion a mono, and the object is a quotient of itself. -/
theorem isSubquotientOf_of_retract [Category.{v} C]
    {Y Z : C} (i : Y ⟶ Z) (r : Z ⟶ Y)
    (h : i ≫ r = 𝟙 Y) : IsSubquotientOf Y Z := by
  haveI : IsSplitMono i := ⟨⟨r, h⟩⟩
  exact ⟨Y, i, 𝟙 Y, inferInstance, inferInstance⟩

/-- `LengthLE Y k` states that the subobject order of `Y` contains
no strictly increasing chain of `k + 2` subobjects; equivalently,
every chain `0 = Y₀ < ⋯ < Y_ℓ = Y` has `ℓ ≤ k`, so the composition
length of `Y` is at most `k`. -/
def LengthLE [Category.{v} C]
    (Y : C) (k : ℕ) : Prop :=
  ∀ f : Fin (k + 2) → Subobject Y, ¬ StrictMono f

end

section

variable (A : Type u)

/-- The unit's endomorphisms are the scalars. -/
def HasScalarUnit [Category.{v} A]
    [Preadditive A] [Linear ℂ A] [MonoidalCategory A] : Prop :=
  Function.Bijective
    (fun c : ℂ => (c • 𝟙 (𝟙_ A) : 𝟙_ A ⟶ 𝟙_ A))

end

section

variable (A : Type u)

/-- Iterated tensor power of an object. -/
def tensorPow [Category.{v} A] [MonoidalCategory A]
    (X : A) : ℕ → A
  | 0 => 𝟙_ A
  | n + 1 => tensorObj (tensorPow X n) X

/-- A mixed tensor power of `X`: `X ^ ⊗ a ⊗ (Xᘁ) ^ ⊗ b`. -/
def mixedPow [Category.{v} A] [MonoidalCategory A]
    [RigidCategory A] (X : A) (a b : ℕ) : A :=
  tensorPow A X a ⊗ tensorPow A (Xᘁ) b

/-- **Finite tensor generation**, in the sense of Deligne's
hypothesis: every object is a subquotient of a finite biproduct of
mixed tensor powers of `X` — a quotient of a subobject of such a
biproduct. -/
def TensorGeneratedBy [Category.{v} A] [MonoidalCategory A]
    [Preadditive A] [HasFiniteBiproducts A] [RigidCategory A] (X : A) : Prop :=
  ∀ Y : A, ∃ (k : ℕ) (ab : Fin k → ℕ × ℕ),
    IsSubquotientOf Y (⨁ fun t => mixedPow A X (ab t).1 (ab t).2)

/-- Every object has moderate tensor-power growth, measured by
composition length. -/
def ModerateLengthGrowth [Category.{v} A] [MonoidalCategory A] : Prop :=
  ∀ Y : A, ∃ C c : ℕ, ∀ N : ℕ, LengthLE (tensorPow A Y N) (C * c ^ N)

end

end

end SymPlGH
