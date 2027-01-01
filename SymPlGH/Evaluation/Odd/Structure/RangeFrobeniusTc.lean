module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges
public import SymPlGH.Decision.Spaces.Pair.NaturalComponent

/-!
# A range Frobenius algebra on a range of the envelope, and on an object of `Tc` (Lemma 15.16, Section 44)

Lemma 15.16 (the symmetric family of the detector ranges), Lemma 15.17
(`J` a special dagger Frobenius algebra in the range of a projection), Section 44 (structure maps
natural for every detector are maps of `Tc`).

* `RangeFrobenius.toKaroubi`: a range Frobenius algebra on the underlying object of a self-adjoint range `X` whose
  projection lies below that of `X` is a range Frobenius algebra of the dagger Karoubi envelope on `X`, with the same
  underlying maps;
* `RangeFrobenius.toTc`: a range Frobenius algebra on the underlying object of an object of `Tc` whose projection,
  product and unit are natural for every detector is a range Frobenius algebra of `Tc`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair RangeMaps

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

section Karoubi

variable {X : DaggerKaroubi D.toComplexDagger} (B : RangeFrobenius D X.obj.X) (hpe : X.obj.p ≫ B.e = B.e)

include hpe

/-- The projection of the range algebra is fixed by the Karoubi projection. -/
theorem e_karoubiProj : B.e ≫ X.obj.p = B.e := by
  have h := congrArg D.adjoint hpe
  rwa [D.adjoint_comp, B.e_adj, X.property] at h

/-- The product lands in the range object. -/
theorem mul_karoubiProj : B.mul ≫ X.obj.p = B.mul := by
  rw [← B.mul_proj, Category.assoc, B.e_karoubiProj hpe]

/-- The unit lands in the range object. -/
theorem unit_karoubiProj : B.unit ≫ X.obj.p = B.unit := by
  rw [← B.unit_supp, Category.assoc, B.e_karoubiProj hpe]

/-- The range multiplication absorbs the Karoubi projection on the second factor. -/
theorem karoubiProj_whiskerLeft_mul : (X.obj.X ◁ X.obj.p) ≫ B.mul = B.mul := by
  rw [← B.whiskerLeft_mul, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hpe]

/-- The range multiplication absorbs the Karoubi projection on the first factor. -/
theorem karoubiProj_whiskerRight_mul : (X.obj.p ▷ X.obj.X) ≫ B.mul = B.mul := by
  rw [← B.whiskerRight_mul, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hpe]

/-- The product absorbs the range projection on both inputs. -/
theorem karoubiProj_tensor_mul : (X.obj.p ⊗ₘ X.obj.p) ≫ B.mul = B.mul := by
  rw [tensor_proj_right _ (B.karoubiProj_whiskerLeft_mul hpe), B.karoubiProj_whiskerRight_mul hpe]

/-- The coproduct lands in the tensor square of the range object. -/
theorem adjoint_mul_karoubiProj : D.adjoint B.mul ≫ (X.obj.p ⊗ₘ X.obj.p) = D.adjoint B.mul := by
  have h := congrArg D.adjoint (B.karoubiProj_tensor_mul hpe)
  rwa [D.adjoint_comp, DaggerKaroubi.adjoint_tensor D, X.property] at h

/-- **A range Frobenius algebra of the dagger Karoubi envelope on a range `X`**, from one on the underlying object of
`X` whose projection lies below that of `X`: the same underlying projection, product and unit. -/
def toKaroubi : RangeFrobenius (DaggerKaroubi.monoidalDagger D) X where
  e := rangeHom B.e (by rw [B.e_karoubiProj hpe, hpe])
  e_idem := DaggerKaroubi.underlying_injective D.toComplexDagger B.e_idem
  e_adj := DaggerKaroubi.underlying_injective D.toComplexDagger B.e_adj
  mul := rangeHom (A := X ⊗ X) B.mul (by
    change (X.obj.p ⊗ₘ X.obj.p) ≫ B.mul ≫ X.obj.p = B.mul
    rw [B.mul_karoubiProj hpe, B.karoubiProj_tensor_mul hpe])
  mul_supp := DaggerKaroubi.underlying_injective D.toComplexDagger B.mul_supp
  unit := rangeHom (A := 𝟙_ _) B.unit (by
    change 𝟙 _ ≫ B.unit ≫ X.obj.p = B.unit
    rw [Category.id_comp, B.unit_karoubiProj hpe])
  unit_supp := DaggerKaroubi.underlying_injective D.toComplexDagger B.unit_supp
  mul_assoc := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change (B.mul ⊗ₘ X.obj.p) ≫ B.mul =
      (((X.obj.p ⊗ₘ X.obj.p) ⊗ₘ X.obj.p) ≫ (α_ X.obj.X X.obj.X X.obj.X).hom) ≫ (X.obj.p ⊗ₘ B.mul) ≫ B.mul
    rw [tensor_proj_right _ (B.karoubiProj_whiskerLeft_mul hpe), B.mul_assoc, associator_naturality,
      Category.assoc, ← Category.assoc (X.obj.p ⊗ₘ (X.obj.p ⊗ₘ X.obj.p)), tensorHom_comp_tensorHom,
      B.karoubiProj_tensor_mul hpe, X.obj.idem, tensor_proj_left _ (B.karoubiProj_whiskerRight_mul hpe)]
  unit_mul := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change (X.obj.p ≫ (λ_ X.obj.X).inv) ≫ (B.unit ⊗ₘ X.obj.p) ≫ B.mul = B.e
    rw [tensor_proj_right _ (B.karoubiProj_whiskerLeft_mul hpe), Category.assoc, B.unit_mul, hpe]
  mul_unit := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change (X.obj.p ≫ (ρ_ X.obj.X).inv) ≫ (X.obj.p ⊗ₘ B.unit) ≫ B.mul = B.e
    rw [tensor_proj_left _ (B.karoubiProj_whiskerRight_mul hpe), Category.assoc, B.mul_unit, hpe]
  special := DaggerKaroubi.underlying_injective D.toComplexDagger B.special
  frobenius := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change (X.obj.p ⊗ₘ D.adjoint B.mul) ≫ (((X.obj.p ⊗ₘ (X.obj.p ⊗ₘ X.obj.p)) ≫
      (α_ X.obj.X X.obj.X X.obj.X).inv) ≫ (B.mul ⊗ₘ X.obj.p)) = B.mul ≫ D.adjoint B.mul
    have hl : D.adjoint B.mul ≫ (X.obj.X ◁ X.obj.p) = D.adjoint B.mul := by
      rw [← B.adjoint_mul_karoubiProj hpe, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, X.obj.idem]
    simp only [Category.assoc]
    rw [← Category.assoc (X.obj.p ⊗ₘ D.adjoint B.mul), tensorHom_comp_tensorHom, X.obj.idem,
      B.adjoint_mul_karoubiProj hpe, MonoidalCategory.tensorHom_def' X.obj.p (D.adjoint B.mul),
      MonoidalCategory.tensorHom_def B.mul X.obj.p, Category.assoc,
      ← Category.assoc (X.obj.p ▷ _), MonoidalCategory.associator_inv_naturality_left, Category.assoc,
      ← Category.assoc ((X.obj.p ▷ _) ▷ _), ← MonoidalCategory.comp_whiskerRight,
      B.karoubiProj_whiskerRight_mul hpe, reassoc_of% B.frobenius, hl]

end Karoubi

section Tc

variable {Ξ : Type} {Xs : Ξ → DetectorPassage D} {gens : Set (NaturalCat Xs)} {T : NaturalComponent Xs gens}
  (B : RangeFrobenius D T.obj.obj) (he : ∀ x, (Xs x).Natural B.e) (hm : ∀ x, (Xs x).Natural B.mul)
  (hu : ∀ x, (Xs x).Natural B.unit)

/-- **A range Frobenius algebra of `Tc`** from one on the underlying object of an object of `Tc` whose projection,
product and unit are natural for every detector (Section 44). -/
def toTc : RangeFrobenius (tcDagger Xs gens) T where
  e := ObjectProperty.homMk ⟨B.e, he⟩
  e_idem := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ B.e_idem)
  e_adj := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ B.e_adj)
  mul := ObjectProperty.homMk (X := T ⊗ T) ⟨B.mul, hm⟩
  mul_supp := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ B.mul_supp)
  unit := ObjectProperty.homMk (X := 𝟙_ _) ⟨B.unit, hu⟩
  unit_supp := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ B.unit_supp)
  mul_assoc := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ B.mul_assoc)
  unit_mul := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ B.unit_mul)
  mul_unit := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ B.mul_unit)
  special := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ B.special)
  frobenius := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ B.frobenius)

end Tc

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
