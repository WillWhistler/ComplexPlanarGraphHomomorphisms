module

public import SymPlGH.Evaluation.Symmetric.CodeOpening

/-!
# Reading maps of ranges as matrices

The matrix of a map of ranges of a typed family, with its behaviour under composition,
whiskering, unitors and scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces.TypedFamily

open CategoryTheory MonoidalCategory Idempotents
open scoped Kronecker Matrix

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)

/-- The matrix of a map of ranges. -/
def rread {X Y : Φ.Ranges} (f : X ⟶ Y) : Word.Mat F₁.dim X.obj.X.word Y.obj.X.word :=
  Obj.read f.hom.f

variable {Φ}

/-- Reading maps of ranges as matrices is injective. -/
theorem rread_injective {X Y : Φ.Ranges} : Function.Injective (Φ.rread (X := X) (Y := Y)) := by
  intro f g h
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  exact Obj.read_injective h

/-- The reading of a composite is the product of the readings. -/
theorem rread_comp {X Y Z : Φ.Ranges} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Φ.rread (f ≫ g) = Φ.rread g * Φ.rread f := Obj.read_comp _ _

/-- The reading is homogeneous. -/
theorem rread_smul {X Y : Φ.Ranges} (c : ℂ) (f : X ⟶ Y) : Φ.rread (c • f) = c • Φ.rread f := rfl

/-- The reading of a right whiskering is a Kronecker product with the range projection. -/
theorem rread_whiskerRight {X Y : Φ.Ranges} (f : X ⟶ Y) (Z : Φ.Ranges) :
    Φ.rread (f ▷ Z) = Φ.rread f ⊗ₖ Obj.read Z.obj.p := Obj.read_tensorHom _ _

/-- The reading of the inverse left unitor is the inverse left unitor of the underlying words times
    the range projection of `X`. -/
theorem rread_leftUnitor_inv (X : Φ.Ranges) :
    Φ.rread (λ_ X).inv = Obj.read (λ_ X.obj.X).inv * Obj.read X.obj.p := Obj.read_comp _ _

/-- The reading of an identity is the range projection. -/
theorem rread_id (X : Φ.Ranges) : Φ.rread (𝟙 X) = Obj.read X.obj.p := rfl

/-- The reading of the left unitor is the range projection of `𝟙 ⊗ X` followed by the left unitor
    of the underlying words. -/
theorem rread_leftUnitor_hom (X : Φ.Ranges) :
    Φ.rread (λ_ X).hom = Obj.read ((𝟙_ Φ.Ranges ⊗ X).obj.p ≫ (λ_ X.obj.X).hom) := rfl

/-- The reading of a left whiskering is a Kronecker product with the range projection. -/
theorem rread_whiskerLeft (X : Φ.Ranges) {Y Z : Φ.Ranges} (f : Y ⟶ Z) :
    Φ.rread (X ◁ f) = Obj.read X.obj.p ⊗ₖ Φ.rread f := Obj.read_tensorHom _ _

/-- The reading of the associator is the range projection of `(X ⊗ Y) ⊗ Z` followed by the
    associator of the underlying words. -/
theorem rread_associator_hom (X Y Z : Φ.Ranges) :
    Φ.rread (α_ X Y Z).hom = Obj.read (((X ⊗ Y) ⊗ Z).obj.p ≫ (α_ X.obj.X Y.obj.X Z.obj.X).hom) := rfl

/-- The reading of the inverse associator is the range projection of `X ⊗ (Y ⊗ Z)` followed by the
    inverse associator of the underlying words. -/
theorem rread_associator_inv (X Y Z : Φ.Ranges) :
    Φ.rread (α_ X Y Z).inv = Obj.read ((X ⊗ (Y ⊗ Z)).obj.p ≫ (α_ X.obj.X Y.obj.X Z.obj.X).inv) := rfl

/-- The reading of an adjoint is the conjugate transpose. -/
theorem rread_adjoint {X Y : Φ.Ranges} (f : X ⟶ Y) :
    Φ.rread (Φ.rangeDagger.adjoint f) = (Φ.rread f)ᴴ := rfl

end SymPlGH.Decision.Spaces.TypedFamily
