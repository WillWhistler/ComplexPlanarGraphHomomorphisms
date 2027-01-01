module

public import SymPlGH.Evaluation.Odd.Structure.CentralRangeCompress
public import SymPlGH.Evaluation.Odd.Structure.VacuumCentreFibre
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusTc

/-!
# Equal positive closures of the cup of a range Frobenius algebra, through ranges, central words and corners

Lemmas 15.17 and 15.16 (the squared norm of the whole unit is the dimension and the form is standard; the form of
`B` is the standard trace; positive partial traces), Lemma 43.6 (compression to a simple-unit corner).

For a range Frobenius algebra `B` on `H` with cup `R = u ≫ m^†`, `CupClosures B` says that the two positive closures
`R ≫ (H ◁ g) ≫ R^†` and `R ≫ (g ▷ H) ≫ R^†` agree for every endomorphism `g` of `H`. It suffices to check this on
maps `g` in the range of the projection (`cupClosures_of_range`), since `R` is supported on `e ⊗ e`. The condition
passes to

* the special dagger Frobenius algebra of the ranges (`rFrob_closure`): its two closures agree for every
  endomorphism of the range, which is the hypothesis of the standard unit norm (`unitNorm_of_closure`);
* the range Frobenius algebra of the central words, when the structure maps are central (`toCentral_cupClosures`);
* the compression to a corner (`compress_cupClosures`), every map of the compressed words being the compression of a
  map of the words.

So the algebra of a corner has equal closures (`cornerAlgebra_closure`) as soon as the uncompressed range Frobenius
algebra has.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

variable {H : C} (B : RangeFrobenius D H)

/-- The cup of a range Frobenius algebra. -/
def cup : 𝟙_ C ⟶ H ⊗ H := B.unit ≫ D.adjoint B.mul

/-- The cup of a range Frobenius algebra is its unit followed by the adjoint multiplication. -/
theorem cup_def : B.cup = B.unit ≫ D.adjoint B.mul := rfl

/-- **The two positive closures of the cup agree at an endomorphism.** -/
def ClosureAt (g : H ⟶ H) : Prop :=
  B.cup ≫ (H ◁ g) ≫ D.adjoint B.cup = B.cup ≫ (g ▷ H) ≫ D.adjoint B.cup

/-- **The two positive closures of the cup agree** for every endomorphism. -/
def CupClosures : Prop := ∀ g : H ⟶ H, B.ClosureAt g

/-- The cup of a range Frobenius algebra is fixed by the unit projection on both factors. -/
theorem cup_tensor_e : B.cup ≫ (B.e ⊗ₘ B.e) = B.cup := by
  rw [cup_def, Category.assoc, B.adjoint_mul_tensor]

/-- The cup absorbs the unit projection on the first factor. -/
theorem cup_tensor_left (F : H ⟶ H) : B.cup ≫ (B.e ⊗ₘ F) = B.cup ≫ (H ◁ F) := by
  rw [cup_def, MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc (D.adjoint B.mul),
    B.adjoint_mul_whiskerRight, Category.assoc]

/-- The cup absorbs the unit projection on the second factor. -/
theorem cup_tensor_right (F : H ⟶ H) : B.cup ≫ (F ⊗ₘ B.e) = B.cup ≫ (F ▷ H) := by
  rw [cup_def, MonoidalCategory.tensorHom_def', Category.assoc, ← Category.assoc (D.adjoint B.mul),
    B.adjoint_mul_whiskerLeft, Category.assoc]

/-- In a closure, the unit projection on the first factor can be dropped. -/
theorem closure_tensor_e_left (F : H ⟶ H) :
    B.cup ≫ (B.e ⊗ₘ F) ≫ D.adjoint B.cup = B.cup ≫ (H ◁ F) ≫ D.adjoint B.cup := by
  rw [← Category.assoc, B.cup_tensor_left, Category.assoc]

/-- In a closure, the unit projection on the second factor can be dropped. -/
theorem closure_tensor_e_right (F : H ⟶ H) :
    B.cup ≫ (F ⊗ₘ B.e) ≫ D.adjoint B.cup = B.cup ≫ (F ▷ H) ≫ D.adjoint B.cup := by
  rw [← Category.assoc, B.cup_tensor_right, Category.assoc]

/-- A map below the projection on one leg of the cup acts as the identity there. -/
theorem cup_tensor_of_left {P : H ⟶ H} (hP : B.e ≫ P = B.e) (G : H ⟶ H) :
    B.cup ≫ (P ⊗ₘ G) = B.cup ≫ (H ◁ G) := by
  calc B.cup ≫ (P ⊗ₘ G) = (B.cup ≫ (B.e ⊗ₘ B.e)) ≫ (P ⊗ₘ G) := by rw [B.cup_tensor_e]
    _ = B.cup ≫ (B.e ⊗ₘ (B.e ≫ G)) := by rw [Category.assoc, tensorHom_comp_tensorHom, hP]
    _ = (B.cup ≫ (B.e ⊗ₘ B.e)) ≫ (H ◁ G) := by
          rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    _ = B.cup ≫ (H ◁ G) := by rw [B.cup_tensor_e]

/-- A projection fixing `e` on the second factor may be dropped after the cup. -/
theorem cup_tensor_of_right {P : H ⟶ H} (hP : B.e ≫ P = B.e) (G : H ⟶ H) :
    B.cup ≫ (G ⊗ₘ P) = B.cup ≫ (G ▷ H) := by
  calc B.cup ≫ (G ⊗ₘ P) = (B.cup ≫ (B.e ⊗ₘ B.e)) ≫ (G ⊗ₘ P) := by rw [B.cup_tensor_e]
    _ = B.cup ≫ ((B.e ≫ G) ⊗ₘ B.e) := by rw [Category.assoc, tensorHom_comp_tensorHom, hP]
    _ = (B.cup ≫ (B.e ⊗ₘ B.e)) ≫ (G ▷ H) := by
          rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    _ = B.cup ≫ (G ▷ H) := by rw [B.cup_tensor_e]

end RangeFrobenius

/-- **Equal closures pass to the range Frobenius algebra of the dagger Karoubi envelope.** -/
theorem RangeFrobenius.toKaroubi_cupClosures {X : DaggerKaroubi D.toComplexDagger} (B : RangeFrobenius D X.obj.X)
    (hpe : X.obj.p ≫ B.e = B.e) (h : B.CupClosures) : (B.toKaroubi hpe).CupClosures := by
  have hP : B.e ≫ X.obj.p = B.e := B.e_karoubiProj hpe
  intro g
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change B.cup ≫ (X.obj.p ⊗ₘ g.hom.f) ≫ D.adjoint B.cup = B.cup ≫ (g.hom.f ⊗ₘ X.obj.p) ≫ D.adjoint B.cup
  rw [← Category.assoc, B.cup_tensor_of_left hP, ← Category.assoc (B.cup), B.cup_tensor_of_right hP,
    Category.assoc, Category.assoc]
  exact h g.hom.f

/-- **Equal closures on the natural maps pass to the range Frobenius algebra of `Tc`.** -/
theorem RangeFrobenius.toTc_cupClosures {Ξ : Type} {Xs : Ξ → DetectorPassage D}
    {gens : Set (NaturalCat Xs)} {T : NaturalComponent Xs gens}
    (B : RangeFrobenius D T.obj.obj) (he : ∀ x, (Xs x).Natural B.e) (hm : ∀ x, (Xs x).Natural B.mul)
    (hu : ∀ x, (Xs x).Natural B.unit)
    (h : ∀ g : T.obj.obj ⟶ T.obj.obj, (∀ x, (Xs x).Natural g) → B.ClosureAt g) :
    (B.toTc he hm hu).CupClosures := by
  intro g
  apply (tcObj Xs gens).ι.map_injective
  apply WideSubcategory.hom_ext
  have a := h g.hom.hom g.hom.2
  exact a

namespace RangeFrobenius

variable {H : C} (B : RangeFrobenius D H)

/-- **The two closures of the cup of the algebra of the ranges agree** when those of the cup of `B` do. -/
theorem rFrob_closure (h : B.CupClosures) (f : B.rFrob.obj ⟶ B.rFrob.obj) :
    frobeniusCup (DaggerKaroubi.monoidalDagger D) B.rFrob.mul B.rFrob.unit ≫ (B.rFrob.obj ◁ f) ≫
        (DaggerKaroubi.monoidalDagger D).adjoint
          (frobeniusCup (DaggerKaroubi.monoidalDagger D) B.rFrob.mul B.rFrob.unit) =
      frobeniusCup (DaggerKaroubi.monoidalDagger D) B.rFrob.mul B.rFrob.unit ≫ (f ▷ B.rFrob.obj) ≫
        (DaggerKaroubi.monoidalDagger D).adjoint
          (frobeniusCup (DaggerKaroubi.monoidalDagger D) B.rFrob.mul B.rFrob.unit) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  have a := (B.closure_tensor_e_left (f.hom.f : H ⟶ H)).trans ((h (f.hom.f : H ⟶ H)).trans
    (B.closure_tensor_e_right (f.hom.f : H ⟶ H)).symm)
  exact a

end RangeFrobenius

end Generic

section Central

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Λ : Type} {Zl : Λ → C}
  (Z : CentralLetters Zl d)

/-- **Equal closures pass to the central words.** -/
theorem RangeFrobenius.toCentral_cupClosures {W : Word Λ} (B : RangeFrobenius d (real Zl W))
    (he : IsCentral Z B.e) (hm : IsCentral Z (U := .tensor W W) (W := W) B.mul)
    (hu : IsCentral Z (U := .empty) (W := W) B.unit) (h : B.CupClosures) :
    (B.toCentral Z he hm hu).CupClosures := by
  intro g
  apply WideSubcategory.hom_ext
  have a := h g.hom
  exact a

end Central

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]
  {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

/-- Every map of compressed words is the compression of a map of words. -/
theorem cmpW_lift {U W : Word Λ} (g : real (fun b => cmp o (D b)) U ⟶ real (fun b => cmp o (D b)) W) :
    cmpW o ((DaggerKaroubi.monoidalDagger d).adjoint (wordι o U) ≫ g.hom ≫ wordι o W) = g := by
  apply ObjectProperty.hom_ext
  rw [cmpW_hom]
  simp only [← Category.assoc]
  rw [wordι_iso, Category.id_comp, Category.assoc, wordι_iso, Category.comp_id]

/-- The cup of a range Frobenius algebra compressed to a corner is the compression of its cup. -/
theorem cmpW_cup {W : Word Λ} (B : RangeFrobenius (DaggerKaroubi.monoidalDagger d) (real D W)) :
    (B.compress (o := o) Z).cup = cmpW o (U := .empty) (W := .tensor W W) B.cup := by
  rw [RangeFrobenius.cup_def, RangeFrobenius.cup_def]
  change cmpW o (U := .empty) B.unit ≫ (Corner.dagger (d := d) (o := o)).adjoint (cmpW o (U := .tensor W W) B.mul) =
    _
  rw [cmpW_adjoint, ← cmpW_comp Z]

/-- **Equal closures pass to the compression to a corner.** -/
theorem RangeFrobenius.compress_cupClosures {W : Word Λ}
    (B : RangeFrobenius (DaggerKaroubi.monoidalDagger d) (real D W)) (h : B.CupClosures) :
    (B.compress (o := o) Z).CupClosures := by
  intro g
  have hg := h ((DaggerKaroubi.monoidalDagger d).adjoint (wordι o W) ≫ g.hom ≫ wordι o W)
  unfold RangeFrobenius.ClosureAt at hg
  rw [← cmpW_lift (o := o) g]
  unfold RangeFrobenius.ClosureAt
  rw [cmpW_cup Z B, cmpW_adjoint (o := o) (D := D) (U := .empty) (W := .tensor W W) B.cup,
    ← cmpW_whiskerLeft, ← cmpW_whiskerRight, ← cmpW_comp Z, ← cmpW_comp Z, ← cmpW_comp Z, ← cmpW_comp Z, hg]

/-- **The two closures of the cup of the algebra of a corner agree** when those of the uncompressed range Frobenius
algebra do. -/
theorem RangeFrobenius.cornerAlgebra_closure {W : Word Λ}
    (B : RangeFrobenius (DaggerKaroubi.monoidalDagger d) (real D W)) (he : IsCentral Z B.e)
    (hm : IsCentral Z (U := .tensor W W) (W := W) B.mul) (hu : IsCentral Z (U := .empty) (W := W) B.unit)
    (h : B.CupClosures) (f : (B.cornerAlgebra o Z he hm hu).obj ⟶ (B.cornerAlgebra o Z he hm hu).obj) :
    frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger (cmpLetters o Z)))
        (B.cornerAlgebra o Z he hm hu).mul (B.cornerAlgebra o Z he hm hu).unit ≫
        ((B.cornerAlgebra o Z he hm hu).obj ◁ f) ≫
        (DaggerKaroubi.monoidalDagger (centralDagger (cmpLetters o Z))).adjoint
          (frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger (cmpLetters o Z)))
            (B.cornerAlgebra o Z he hm hu).mul (B.cornerAlgebra o Z he hm hu).unit) =
      frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger (cmpLetters o Z)))
        (B.cornerAlgebra o Z he hm hu).mul (B.cornerAlgebra o Z he hm hu).unit ≫
        (f ▷ (B.cornerAlgebra o Z he hm hu).obj) ≫
        (DaggerKaroubi.monoidalDagger (centralDagger (cmpLetters o Z))).adjoint
          (frobeniusCup (DaggerKaroubi.monoidalDagger (centralDagger (cmpLetters o Z)))
            (B.cornerAlgebra o Z he hm hu).mul (B.cornerAlgebra o Z he hm hu).unit) :=
  RangeFrobenius.rFrob_closure _
    (RangeFrobenius.toCentral_cupClosures (cmpLetters o Z) _ _ _ _ (B.compress_cupClosures Z h)) f

end Corner

end SymPlGH.Evaluation.Odd.Structure
