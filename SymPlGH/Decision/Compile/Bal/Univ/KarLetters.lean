module

public import SymPlGH.Decision.Spaces.Pair.CompressLetters
public import SymPlGH.Core.IdempotentCompletionHalfBraiding

/-!
# Central letters on the self-adjoint ranges

Lemma 43.1, with sums and ranges included.
Central letters `Z` of a `ℂ`-linear monoidal dagger category `C` (`Sharp.CentralLetters`) give
central letters of its self-adjoint ranges (`TargetRanges d`): the letter `a` is the range of the
identity of `D a` (`rangeLetter`), and its half-braiding at a range `Y = (X, p)` is the
half-braiding of `D a` at `X` cut down by `p` (`rangeLetters`). Naturality, the tensor and unit
equations, unitarity and the symmetry on letters are those of `Z` on the underlying maps.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable (d) in
/-- The range of the identity of an object. -/
def rangeLetter (X : C) : TargetRanges d := ⟨(toKaroubi C).obj X, d.adjoint_id X⟩

variable {Λ : Type} {D : Λ → C} (Z : CentralLetters D d)

/-- The swap of a letter commutes with the projection of a range. -/
theorem hb_balance (a : Λ) (Y : TargetRanges d) :
    D a ◁ Y.obj.p ≫ Z.hb a Y.obj.X = Z.hb a Y.obj.X ≫ Y.obj.p ▷ D a :=
  Z.natural a Y.obj.p

/-- The underlying map of the half-braiding at a range. -/
def rhbU (a : Λ) (Y : TargetRanges d) : D a ⊗ Y.obj.X ⟶ Y.obj.X ⊗ D a :=
  D a ◁ Y.obj.p ≫ Z.hb a Y.obj.X

/-- The underlying swap on a range is fixed by the projections. -/
theorem rhbU_comm (a : Λ) (Y : TargetRanges d) :
    (𝟙 (D a) ⊗ₘ Y.obj.p) ≫ rhbU Z a Y ≫ (Y.obj.p ⊗ₘ 𝟙 (D a)) = rhbU Z a Y := by
  rw [id_tensorHom, tensorHom_id, rhbU]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Y.obj.idem, reassoc_of% (hb_balance Z a Y),
    ← comp_whiskerRight, Y.obj.idem, ← hb_balance]

/-- The half-braiding of a letter at a range. -/
def rhb (a : Λ) (Y : TargetRanges d) : rangeLetter d (D a) ⊗ Y ⟶ Y ⊗ rangeLetter d (D a) :=
  ObjectProperty.homMk ⟨rhbU Z a Y, rhbU_comm Z a Y⟩

local notation "dK" => DaggerKaroubi.monoidalDagger d

/-- The swap on ranges is natural. -/
theorem rhb_natural (a : Λ) {Y Y' : TargetRanges d} (f : Y ⟶ Y') :
    rangeLetter d (D a) ◁ f ≫ rhb Z a Y' = rhb Z a Y ≫ f ▷ rangeLetter d (D a) := by
  apply DaggerKaroubi.underlying_injective
  change (𝟙 (D a) ⊗ₘ f.hom.f) ≫ rhbU Z a Y' = rhbU Z a Y ≫ (f.hom.f ⊗ₘ 𝟙 (D a))
  rw [id_tensorHom, tensorHom_id, rhbU, rhbU, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Karoubi.comp_p, Z.natural, hb_balance Z a Y, Category.assoc, ← comp_whiskerRight,
    Karoubi.p_comp]

/-- The swap with the unit range is the unitors. -/
theorem rhb_unit (a : Λ) :
    rhb Z a (𝟙_ (TargetRanges d)) = (ρ_ (rangeLetter d (D a))).hom ≫ (λ_ (rangeLetter d (D a))).inv := by
  apply DaggerKaroubi.underlying_injective
  change D a ◁ 𝟙 (𝟙_ C) ≫ Z.hb a (𝟙_ C) = ((𝟙 (D a) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (D a)).hom) ≫ (𝟙 (D a) ≫ (λ_ (D a)).inv)
  rw [Z.unit]
  simp

/-- The adjoint of the swap on a range followed by the swap is the identity. -/
theorem rhb_unitary (a : Λ) (Y : TargetRanges d) :
    (dK).adjoint (rhb Z a Y) ≫ rhb Z a Y = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  change d.adjoint (rhbU Z a Y) ≫ rhbU Z a Y = Y.obj.p ⊗ₘ 𝟙 (D a)
  have hp : d.adjoint Y.obj.p = Y.obj.p := Y.property
  rw [rhbU, d.adjoint_comp, d.adjoint_whiskerLeft, hp, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Y.obj.idem, hb_balance, ← Category.assoc,
    Z.unitary, Category.id_comp, tensorHom_id]

/-- The swap on a range followed by its adjoint is the identity. -/
theorem rhb_unitary' (a : Λ) (Y : TargetRanges d) :
    rhb Z a Y ≫ (dK).adjoint (rhb Z a Y) = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  change rhbU Z a Y ≫ d.adjoint (rhbU Z a Y) = 𝟙 (D a) ⊗ₘ Y.obj.p
  have hp : d.adjoint Y.obj.p = Y.obj.p := Y.property
  rw [rhbU, d.adjoint_comp, d.adjoint_whiskerLeft, hp, Category.assoc,
    ← Category.assoc (Z.hb a Y.obj.X), Z.unitary', Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp, Y.obj.idem, id_tensorHom]

/-- Swapping two letters twice is the identity. -/
theorem rhb_symm (a b : Λ) :
    rhb Z a (rangeLetter d (D b)) ≫ rhb Z b (rangeLetter d (D a)) = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  change (D a ◁ 𝟙 (D b) ≫ Z.hb a (D b)) ≫ (D b ◁ 𝟙 (D a) ≫ Z.hb b (D a)) = 𝟙 (D a) ⊗ₘ 𝟙 (D b)
  simp [Z.symm]

/-- The swap of a letter commutes with the corner projections. -/
theorem hb_cornerBalance (a : Λ) (Y : TargetRanges d) :
    (IdempotentCompletion.tensorObj ((toKaroubi C).obj (D a)) Y.obj).p ≫ Z.hb a Y.obj.X =
      Z.hb a Y.obj.X ≫ (IdempotentCompletion.tensorObj Y.obj ((toKaroubi C).obj (D a))).p := by
  change (𝟙 (D a) ⊗ₘ Y.obj.p) ≫ Z.hb a Y.obj.X = Z.hb a Y.obj.X ≫ (Y.obj.p ⊗ₘ 𝟙 (D a))
  rw [id_tensorHom, tensorHom_id]; exact hb_balance Z a Y

/-- The swap on a range is the corner map of the swap. -/
theorem rhb_hom (a : Λ) (Y : TargetRanges d) :
    (rhb Z a Y).hom = cornerHom (X := IdempotentCompletion.tensorObj ((toKaroubi C).obj (D a)) Y.obj)
      (Y := IdempotentCompletion.tensorObj Y.obj ((toKaroubi C).obj (D a))) (Z.hb a Y.obj.X) (hb_cornerBalance Z a Y) := by
  apply Karoubi.hom_ext
  change D a ◁ Y.obj.p ≫ Z.hb a Y.obj.X = (𝟙 (D a) ⊗ₘ Y.obj.p) ≫ Z.hb a Y.obj.X
  rw [id_tensorHom]

set_option backward.isDefEq.respectTransparency.types false in
/-- The swap with a tensor of ranges is the swaps with each factor between associators. -/
theorem rhb_tensor (a : Λ) (Y Y' : TargetRanges d) :
    rhb Z a (Y ⊗ Y') = (α_ _ _ _).inv ≫ rhb Z a Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ rhb Z a Y' ≫
      (α_ _ _ _).inv := by
  apply ObjectProperty.hom_ext
  change (rhb Z a (Y ⊗ Y')).hom =
    (IdempotentCompletion.associator ((toKaroubi C).obj (D a)) Y.obj Y'.obj).inv ≫
      IdempotentCompletion.tensorHom (rhb Z a Y).hom (𝟙 Y'.obj) ≫
      (IdempotentCompletion.associator Y.obj ((toKaroubi C).obj (D a)) Y'.obj).hom ≫
      IdempotentCompletion.tensorHom (𝟙 Y.obj) (rhb Z a Y').hom ≫
      (IdempotentCompletion.associator Y.obj Y'.obj ((toKaroubi C).obj (D a))).inv
  rw [rhb_hom, rhb_hom, rhb_hom]
  erw [corner_whiskerRight, corner_whiskerLeft]
  simp only [IdempotentCompletion.associator, cornerIso]
  erw [cornerHom_comp, cornerHom_comp, cornerHom_comp, cornerHom_comp]
  apply Karoubi.hom_ext
  simp only [cornerHom_f]
  congr 1
  exact Z.tensor a Y.obj.X Y'.obj.X

variable (d) in
/-- **Central letters of the self-adjoint ranges** from central letters of `C`. -/
def rangeLetters : CentralLetters (fun a => rangeLetter d (D a)) (dK) where
  hb := rhb Z
  natural a _ _ f := rhb_natural Z a f
  tensor a Y Y' := rhb_tensor Z a Y Y'
  unit a := rhb_unit Z a
  unitary a Y := rhb_unitary Z a Y
  unitary' a Y := rhb_unitary' Z a Y
  symm a b := rhb_symm Z a b

end SymPlGH.Decision.Spaces.Pair
