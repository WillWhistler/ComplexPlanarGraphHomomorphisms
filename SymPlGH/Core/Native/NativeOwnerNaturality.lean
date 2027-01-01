module

public import SymPlGH.Core.Native.NativeOwnerNormalForm
public import SymPlGH.Core.Physical.PhysicalPassage

/-!
# Passage squares of composed owners

The body maps keep their whole-boundary squares under composition,
tensor and the inverse current transport. The filled reads remain
separate from the bodies.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory PhysicalPassage

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}

/-- Composition of bodies needs the squares of the bank expansion
and of both original bodies. -/
theorem compBody_natural
    {M M₁ M₂ U V W : C} {p : Passages host M} {p₁ : Passages host M₁} {p₂ : Passages host M₂}
    {u : Passages host U} {v : Passages host V} {w : Passages host W}
    {expand : M ⟶ M₂ ⊗ M₁} {J₁ : M₁ ⊗ U ⟶ V} {J₂ : M₂ ⊗ V ⟶ W}
    (expands : Natural p (pair p₂ p₁) expand)
    (first : Natural (pair p₁ u) v J₁) (second : Natural (pair p₂ v) w J₂) :
    Natural (pair p u) w (compBody expand J₁ J₂) := by
  have prepend : Natural (pair p₂ (pair p₁ u)) (pair p₂ v) (M₂ ◁ J₁) := by
    simpa only [id_tensorHom] using natural_tensor (natural_id p₂) first
  have expandsWord : Natural (pair p u) (pair (pair p₂ p₁) u) (expand ▷ U) := by
    simpa only [tensorHom_id] using natural_tensor expands (natural_id u)
  exact natural_comp expandsWord
    (natural_comp (natural_associator p₂ p₁ u) (natural_comp prepend second))

/-- Moving the transported vacuum to the right of one input
uses the whole inverse square on that input. -/
theorem distributeBodies_natural
    {M₁ M₂ N X Y : C} {p₁ : Passages host M₁} {p₂ : Passages host M₂}
    {q : Passages host N} {x : Passages host X} {y : Passages host Y}
    {back : N ⊗ X ⟶ X ⊗ M₂} (moves : Natural (pair q x) (pair x p₂) back) :
    Natural (pair (pair p₁ q) (pair x y)) (pair (pair p₁ x) (pair p₂ y))
      (distributeBodies back) := by
  have moveMiddle : Natural (pair q (pair x y)) (pair x (pair p₂ y))
      ((α_ N X Y).inv ≫ (back ▷ Y) ≫ (α_ X M₂ Y).hom) := by
    have extend : Natural (pair (pair q x) y) (pair (pair x p₂) y) (back ▷ Y) := by
      simpa only [tensorHom_id] using natural_tensor moves (natural_id y)
    exact natural_comp (natural_inverse (α_ N X Y) (natural_associator q x y))
      (natural_comp extend (natural_associator x p₂ y))
  have insert : Natural (pair p₁ (pair q (pair x y))) (pair p₁ (pair x (pair p₂ y)))
      (M₁ ◁ ((α_ N X Y).inv ≫ (back ▷ Y) ≫ (α_ X M₂ Y).hom)) := by
    simpa only [id_tensorHom] using natural_tensor (natural_id p₁) moveMiddle
  exact natural_comp (natural_associator p₁ q (pair x y)) (natural_comp insert
    (natural_inverse (α_ M₁ X (M₂ ⊗ Y)) (natural_associator p₁ x (pair p₂ y))))

/-- The tensor body is natural. -/
theorem tensorBody_natural
    {M M₁ M₂ N X Y U V : C} {p : Passages host M} {p₁ : Passages host M₁}
    {p₂ : Passages host M₂} {q : Passages host N} {x : Passages host X} {y : Passages host Y}
    {u : Passages host U} {v : Passages host V} {expand : M ⟶ M₁ ⊗ N}
    (transport : X ⊗ M₂ ≅ N ⊗ X) (moves : Natural (pair x p₂) (pair q x) transport.hom)
    {J₁ : M₁ ⊗ X ⟶ U} {J₂ : M₂ ⊗ Y ⟶ V}
    (expands : Natural p (pair p₁ q) expand)
    (first : Natural (pair p₁ x) u J₁) (second : Natural (pair p₂ y) v J₂) :
    Natural (pair p (pair x y)) (pair u v) (tensorBody expand transport.inv J₁ J₂) := by
  have expandsWord :
      Natural (pair p (pair x y)) (pair (pair p₁ q) (pair x y)) (expand ▷ (X ⊗ Y)) := by
    simpa only [tensorHom_id] using natural_tensor expands (natural_id (pair x y))
  exact natural_comp expandsWord
    (natural_comp (distributeBodies_natural (natural_inverse transport moves))
      (natural_tensor first second))

end SymPlGH.NativeOwner
