module

public import SymPlGH.Tensor.Category.TensorPow

/-!
# Concatenation of tensor powers

`X ^ ⊗ a ⊗ X ^ ⊗ b ≅ X ^ ⊗ (a + b)`, by the recursion of the tensor power: the empty second
power is absorbed by the right unitor, and one further factor reassociates off the second power
and whiskers the previous stage.
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory MonoidalCategory

universe u v

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- **The concatenation isomorphism** of two tensor powers. -/
noncomputable def tensorPowConcat (X : A) (a : ℕ) :
    (b : ℕ) → (tensorPow A X a ⊗ tensorPow A X b ≅ tensorPow A X (a + b))
  | 0 => ρ_ (tensorPow A X a)
  | b + 1 =>
      (α_ (tensorPow A X a) (tensorPow A X b) X).symm ≪≫
        whiskerRightIso (tensorPowConcat X a b) X

end SymPlGH
