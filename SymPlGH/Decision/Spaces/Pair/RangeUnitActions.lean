module

public import SymPlGH.Decision.Spaces.Pair.Corner

/-!
# The unit actions of the ranges read on the underlying objects

The left and right actions of a scalar of the self-adjoint ranges on a range, read on the underlying object, are the
left and right unit actions of the underlying scalar compressed by the projection of the range
(`leftAction_underlying`, `rightAction_underlying`); so a scalar acting in the same way from both sides of a range acts
so on the underlying object (`unitPassesRange_of_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- `o` acts in the same way from both sides of a range, read on the underlying object. -/
def UnitPassesRange (o : 𝟙_ C ⟶ 𝟙_ C) (X : TargetRanges d) : Prop :=
  X.obj.p ≫ leftUnitEnd X.obj.X o = X.obj.p ≫ rightUnitEnd X.obj.X o

section Read

/-- The left action of a scalar of the ranges, read on the underlying object. -/
theorem leftAction_underlying (X : TargetRanges d) (u : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d)) :
    ((λ_ X).inv ≫ (u ▷ X) ≫ (λ_ X).hom).hom.f = X.obj.p ≫ leftUnitEnd X.obj.X u.hom.f := by
  change (X.obj.p ≫ (λ_ X.obj.X).inv) ≫ ((u.hom.f ⊗ₘ X.obj.p) ≫ ((𝟙 _ ⊗ₘ X.obj.p) ≫ (λ_ X.obj.X).hom)) = _
  simp only [Category.assoc]
  rw [← Category.assoc (u.hom.f ⊗ₘ X.obj.p), tensorHom_comp_tensorHom, Category.comp_id, X.obj.idem,
    tensorHom_def, Category.assoc]
  erw [leftUnitor_naturality]
  refine Eq.trans (by simp only [leftUnitEnd, Category.assoc])
    (?_ : X.obj.p ≫ leftUnitEnd X.obj.X u.hom.f ≫ X.obj.p = _)
  rw [leftUnitEnd_natural, ← Category.assoc, X.obj.idem]

/-- The right action of a scalar of the ranges, read on the underlying object. -/
theorem rightAction_underlying (X : TargetRanges d) (u : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d)) :
    ((ρ_ X).inv ≫ (X ◁ u) ≫ (ρ_ X).hom).hom.f = X.obj.p ≫ rightUnitEnd X.obj.X u.hom.f := by
  change (X.obj.p ≫ (ρ_ X.obj.X).inv) ≫ ((X.obj.p ⊗ₘ u.hom.f) ≫ ((X.obj.p ⊗ₘ 𝟙 _) ≫ (ρ_ X.obj.X).hom)) = _
  simp only [Category.assoc]
  rw [← Category.assoc (X.obj.p ⊗ₘ u.hom.f), tensorHom_comp_tensorHom, Category.comp_id, X.obj.idem,
    tensorHom_def', Category.assoc]
  erw [rightUnitor_naturality]
  refine Eq.trans (by simp only [rightUnitEnd, Category.assoc])
    (?_ : X.obj.p ≫ rightUnitEnd X.obj.X u.hom.f ≫ X.obj.p = _)
  rw [rightUnitEnd_natural, ← Category.assoc, X.obj.idem]

/-- A scalar of the ranges acting in the same way from both sides of a range acts so on the underlying range. -/
theorem unitPassesRange_of_comm (X : TargetRanges d) (u : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d))
    (h : (λ_ X).inv ≫ (u ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ u) ≫ (ρ_ X).hom) :
    UnitPassesRange u.hom.f X := by
  have e := congrArg (fun g => g.hom.f) h
  rw [leftAction_underlying, rightAction_underlying] at e
  exact e

end Read

end SymPlGH.Decision.Spaces.Pair
