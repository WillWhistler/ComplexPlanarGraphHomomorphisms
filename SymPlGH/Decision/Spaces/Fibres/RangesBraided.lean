module

public import SymPlGH.Decision.Spaces.Fibres.Ranges

/-!
# The braiding of the ranges of a braided dagger category

The ranges (self-adjoint idempotents) of a braided monoidal dagger category inherit the braiding of
the idempotent completion; it is unitary when that of the category is (`range_braided_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces.Fibres

open CategoryTheory MonoidalCategory Idempotents SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v

variable {T : Type u} [Category.{v} T] [MonoidalCategory T] [Preadditive T] [Linear ℂ T]
  [MonoidalPreadditive T] [MonoidalLinear ℂ T] [BraidedCategory T]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal IdempotentCompletion.braided
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable (D : MonoidalDagger T)

omit [MonoidalPreadditive T] [MonoidalLinear ℂ T] in
/-- **The braiding of the ranges is unitary** when that of a braided `T` is. -/
theorem range_braided_unitary (unitary : ∀ X Y : T, D.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (P Q : DaggerKaroubi D.toComplexDagger) :
    (DaggerKaroubi.monoidalDagger D).adjoint (β_ P Q).hom = (β_ P Q).inv := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change D.adjoint ((P.obj.p ⊗ₘ Q.obj.p) ≫ (β_ P.obj.X Q.obj.X).hom) =
    (Q.obj.p ⊗ₘ P.obj.p) ≫ (β_ P.obj.X Q.obj.X).inv
  have hp : D.adjoint P.obj.p = P.obj.p := P.property
  have hq : D.adjoint Q.obj.p = Q.obj.p := Q.property
  rw [D.adjoint_comp, unitary, DaggerKaroubi.adjoint_tensor, hp, hq]
  exact (BraidedCategory.braiding_inv_naturality Q.obj.p P.obj.p).symm

end SymPlGH.Decision.Spaces.Fibres
