module

public import SymPlGH.Core.FixedReferenceRead

/-!
# The filled read of the two-vacuum owner body

An owner is a body with an ordered right-bank and left-bank input.
A supplied finite bank expansion creates exactly the two child
vacuum inputs for each body. The composition and tensor constructors
retain each body once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory FixedReference

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The whole-map read of the owner, keeping both vacuum inputs
in their original order. One bank can be the tensor unit. -/
def filled {B A U V : C} (ωB : 𝟙_ C ⟶ B) (ωA : 𝟙_ C ⟶ A)
    (J : (B ⊗ A) ⊗ U ⟶ V) : U ⟶ V :=
  feed (pairState ωB ωA) U ≫ J

/-- Feeding and then expanding is feeding the expanded state. -/
@[reassoc]
theorem feed_expansion {M N U : C} (p : 𝟙_ C ⟶ M) (expand : M ⟶ N) :
    feed p U ≫ expand ▷ U = feed (p ≫ expand) U := by
  unfold feed
  rw [comp_whiskerRight, Category.assoc]

/-- The owner for a composite. The finite bank expansion
supplies the vacua of the second body before those of the first. -/
def compBody {M M₁ M₂ U V W : C} (expand : M ⟶ M₂ ⊗ M₁)
    (J₁ : M₁ ⊗ U ⟶ V) (J₂ : M₂ ⊗ V ⟶ W) : M ⊗ U ⟶ W :=
  (expand ▷ U) ≫ (α_ M₂ M₁ U).hom ≫ M₂ ◁ J₁ ≫ J₂

/-- Split the two newly fed inputs around the live word using
the inverse transport of the second owner's vacuum. -/
def distributeBodies {M₁ M₂ N X Y : C} (back : N ⊗ X ⟶ X ⊗ M₂) :
    (M₁ ⊗ N) ⊗ (X ⊗ Y) ⟶ (M₁ ⊗ X) ⊗ (M₂ ⊗ Y) :=
  (α_ M₁ N (X ⊗ Y)).hom ≫
    M₁ ◁ ((α_ N X Y).inv ≫ (back ▷ Y) ≫ (α_ X M₂ Y).hom) ≫
    (α_ M₁ X (M₂ ⊗ Y)).inv

/-- The tensor constructor stores the finite expansion, the
whole inverse transport and both original bodies. -/
def tensorBody {M M₁ M₂ N X Y U V : C}
    (expand : M ⟶ M₁ ⊗ N) (back : N ⊗ X ⟶ X ⊗ M₂)
    (J₁ : M₁ ⊗ X ⟶ U) (J₂ : M₂ ⊗ Y ⟶ V) : M ⊗ (X ⊗ Y) ⟶ U ⊗ V :=
  (expand ▷ (X ⊗ Y)) ≫ distributeBodies back ≫ (J₁ ⊗ₘ J₂)

/-- Feeding a pair state and distributing gives the tensor of the feeds. -/
theorem feed_distributeBodies {M₁ M₂ N X Y : C}
    (p₁ : 𝟙_ C ⟶ M₁) (p₂ : 𝟙_ C ⟶ M₂) (q : 𝟙_ C ⟶ N)
    (back : N ⊗ X ⟶ X ⊗ M₂)
    (passes : (q ▷ X) ≫ back = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ p₂) :
    feed (pairState p₁ q) (X ⊗ Y) ≫ distributeBodies back =
      feed p₁ X ⊗ₘ feed p₂ Y := by
  unfold feed pairState distributeBodies
  simp only [MonoidalCategory.tensorHom_def,comp_whiskerRight,Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (p₁ ▷ (X ⊗ Y)) ⊗≫ ((M₁ ◁ ((q ▷ X) ≫ back)) ▷ Y) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [passes]; monoidal

/-- Read the tensor constructor as the ordered tensor of the
two independent filled maps. The forward transport is used
only through its exact vacuum law. -/
theorem feed_tensorBody {M M₁ M₂ N X Y U V : C}
    (p : 𝟙_ C ⟶ M) (p₁ : 𝟙_ C ⟶ M₁) (p₂ : 𝟙_ C ⟶ M₂) (q : 𝟙_ C ⟶ N)
    (expand : M ⟶ M₁ ⊗ N) (vacua : p ≫ expand = pairState p₁ q)
    (transport : X ⊗ M₂ ≅ N ⊗ X)
    (keepsVacuum : (ρ_ X).inv ≫ X ◁ p₂ ≫ transport.hom = feed q X)
    (J₁ : M₁ ⊗ X ⟶ U) (J₂ : M₂ ⊗ Y ⟶ V) :
    feed p (X ⊗ Y) ≫ tensorBody expand transport.inv J₁ J₂ =
      (feed p₁ X ≫ J₁) ⊗ₘ (feed p₂ Y ≫ J₂) := by
  have readBack : feed q X ≫ transport.inv = (ρ_ X).inv ≫ X ◁ p₂ := by
    rw [← keepsVacuum]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have passes : (q ▷ X) ≫ transport.inv = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ p₂ := by
    rw [← readBack, feed, ← Category.assoc (λ_ X).hom, Iso.hom_inv_id_assoc]
  unfold tensorBody
  rw [feed_expansion_assoc, vacua, reassoc_of% (feed_distributeBodies (Y := Y) p₁ p₂ q transport.inv passes),
    tensorHom_comp_tensorHom]

end SymPlGH.NativeOwner
