module

public import SymPlGH.Evaluation.Odd.Structure.CornerCentreReading
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusBlocksOne

/-!
# A diagonal ideal of the algebra of a corner from a central point on the word (Lemma 15.17)

Lemma 15.17, Lemma 43.6
(compression to a simple-unit corner).

For a range Frobenius algebra `B` on `H` and a point `w` of its range, write `L_w`, `R_w` for the left and the right
products by `w` on `H`.

* `RangeFrobenius.underlying_algPointMul`: the left product by the point of ranges of `w` is `L_w`;
* `RangeFrobenius.rFrob_pointIdeal`: **if `L_w = R_w`, `w L_w = w`, `w ≠ 0` and the symmetry fixes the product on
  `L_w ⊗ L_w`, the point of ranges of `w` is a nonzero central idempotent of the algebra of the ranges whose ideal is
  braided commutative**;
* `RangeFrobenius.cornerAlgebra_unit_or_pointIdeal`: on a central word, with the laws of `w` written on the word, the
  cabled self-crossing in place of the symmetry, and the unit a map out of `w`, **at every simple-unit corner the
  unit of the algebra is zero or the compression of `w` is the unit of a diagonal ideal**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents Limits
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open RangeMaps

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
  SymPlGH.Decision.Spaces.Pair.Corner.monoidal
  SymPlGH.IdempotentCompletion.symmetric

universe u v

section Ranges

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

variable {H : C} (B : RangeFrobenius D H)

/-- The left product by a point on `H`. -/
def pointL (w : 𝟙_ C ⟶ H) : H ⟶ H := (λ_ H).inv ≫ (w ▷ H) ≫ B.mul

/-- The right product by a point on `H`. -/
def pointR (w : 𝟙_ C ⟶ H) : H ⟶ H := (ρ_ H).inv ≫ (H ◁ w) ≫ B.mul

/-- A point of the range as a point of the ranges. -/
def rPt (w : 𝟙_ C ⟶ H) (hw : w ≫ B.e = w) : 𝟙_ (DaggerKaroubi D.toComplexDagger) ⟶ B.rObj :=
  rangeHom w (by change 𝟙 (𝟙_ C) ≫ w ≫ B.e = w; rw [Category.id_comp, hw])

/-- Left multiplication by a point, cut by the unit projection, is `pointL`. -/
theorem pointL_eq (w : 𝟙_ C ⟶ H) :
    B.e ≫ (λ_ H).inv ≫ (w ⊗ₘ B.e) ≫ B.mul = B.pointL w := by
  unfold pointL
  rw [B.tensor_e_mul, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, B.whiskerLeft_mul]

/-- Right multiplication by a point, cut by the unit projection, is `pointR`. -/
theorem pointR_eq (w : 𝟙_ C ⟶ H) :
    B.e ≫ (ρ_ H).inv ≫ (B.e ⊗ₘ w) ≫ B.mul = B.pointR w := by
  unfold pointR
  rw [B.e_tensor_mul, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, B.whiskerRight_mul]

/-- **The left product by the point of ranges of `w` is `L_w`.** -/
theorem underlying_algPointMul (w : 𝟙_ C ⟶ H) (hw : w ≫ B.e = w) :
    DaggerKaroubi.underlying D.toComplexDagger (algPointMul B.rFrob (B.rPt w hw)) = B.pointL w := by
  change (B.e ≫ (λ_ H).inv) ≫ (w ⊗ₘ B.e) ≫ B.mul = _
  rw [Category.assoc]
  exact B.pointL_eq w

/-- **The right product by the point of ranges of `w` is `R_w`.** -/
theorem underlying_rightPointMul (w : 𝟙_ C ⟶ H) (hw : w ≫ B.e = w) :
    DaggerKaroubi.underlying D.toComplexDagger
      ((ρ_ B.rFrob.obj).inv ≫ (B.rFrob.obj ◁ B.rPt w hw) ≫ B.rFrob.mul) = B.pointR w := by
  change (B.e ≫ (ρ_ H).inv) ≫ (B.e ⊗ₘ w) ≫ B.mul = _
  rw [Category.assoc]
  exact B.pointR_eq w

/-- **A central idempotent point with a braided commutative ideal on `H` is the unit of a diagonal ideal of the
algebra of the ranges** (Lemma 15.17). -/
theorem rFrob_pointIdeal (w : 𝟙_ C ⟶ H) (hw : w ≫ B.e = w) (hc : B.pointL w = B.pointR w)
    (hxx : w ≫ B.pointL w = w) (hw0 : w ≠ 0)
    (hcomm : (B.pointL w ⊗ₘ B.pointL w) ≫ (β_ H H).hom ≫ B.mul = (B.pointL w ⊗ₘ B.pointL w) ≫ B.mul) :
    ((λ_ B.rFrob.obj).inv ≫ (B.rPt w hw ▷ B.rFrob.obj) ≫ B.rFrob.mul =
        (ρ_ B.rFrob.obj).inv ≫ (B.rFrob.obj ◁ B.rPt w hw) ≫ B.rFrob.mul) ∧
      (B.rPt w hw ≫ (λ_ B.rFrob.obj).inv ≫ (B.rPt w hw ▷ B.rFrob.obj) ≫ B.rFrob.mul = B.rPt w hw) ∧
      B.rPt w hw ≠ 0 ∧
      ((algPointMul B.rFrob (B.rPt w hw) ⊗ₘ algPointMul B.rFrob (B.rPt w hw)) ≫
          (β_ B.rFrob.obj B.rFrob.obj).hom ≫ B.rFrob.mul =
        (algPointMul B.rFrob (B.rPt w hw) ⊗ₘ algPointMul B.rFrob (B.rPt w hw)) ≫ B.rFrob.mul) := by
  have hL := B.underlying_algPointMul w hw
  have hR := B.underlying_rightPointMul w hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply DaggerKaroubi.underlying_injective D.toComplexDagger
    exact hL.trans (hc.trans hR.symm)
  · apply DaggerKaroubi.underlying_injective D.toComplexDagger
    have e1 : DaggerKaroubi.underlying D.toComplexDagger
        (B.rPt w hw ≫ (λ_ B.rFrob.obj).inv ≫ (B.rPt w hw ▷ B.rFrob.obj) ≫ B.rFrob.mul) =
        w ≫ DaggerKaroubi.underlying D.toComplexDagger (algPointMul B.rFrob (B.rPt w hw)) := rfl
    rw [e1, hL]
    exact hxx
  · intro h0
    apply hw0
    have e1 := congrArg (DaggerKaroubi.underlying D.toComplexDagger) h0
    exact e1
  · apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change (DaggerKaroubi.underlying D.toComplexDagger (algPointMul B.rFrob (B.rPt w hw)) ⊗ₘ
        DaggerKaroubi.underlying D.toComplexDagger (algPointMul B.rFrob (B.rPt w hw))) ≫
        ((B.e ⊗ₘ B.e) ≫ (β_ H H).hom) ≫ B.mul =
      (DaggerKaroubi.underlying D.toComplexDagger (algPointMul B.rFrob (B.rPt w hw)) ⊗ₘ
        DaggerKaroubi.underlying D.toComplexDagger (algPointMul B.rFrob (B.rPt w hw))) ≫ B.mul
    rw [hL]
    have hLe : B.pointL w ≫ B.e = B.pointL w := by
      unfold pointL
      rw [Category.assoc, Category.assoc, B.mul_proj]
    have key : (B.pointL w ⊗ₘ B.pointL w) ≫ ((B.e ⊗ₘ B.e) ≫ (β_ H H).hom) ≫ B.mul =
        (B.pointL w ⊗ₘ B.pointL w) ≫ (β_ H H).hom ≫ B.mul := by
      rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, hLe, Category.assoc]
    exact key.trans hcomm

end RangeFrobenius

end Ranges

section Corners

open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

namespace RangeFrobenius

variable {W : Word Λ} (B : RangeFrobenius (DaggerKaroubi.monoidalDagger d) (real D W))
  (he : IsCentral Z B.e) (hm : IsCentral Z (U := .tensor W W) (W := W) B.mul)
  (hu : IsCentral Z (U := .empty) (W := W) B.unit) (o : 𝟙_ C ⟶ 𝟙_ C) [Fact (UnitProj d o)]

/-- The left product by a point on the word. -/
def wordPointL (w : real D .empty ⟶ real D W) : real D W ⟶ real D W :=
  (λ_ (real D W)).inv ≫ (w ▷ real D W) ≫ B.mul

/-- The right product by a point on the word. -/
def wordPointR (w : real D .empty ⟶ real D W) : real D W ⟶ real D W :=
  (ρ_ (real D W)).inv ≫ (real D W ◁ w) ≫ B.mul

include Z in
/-- Compression to a corner commutes with left multiplication by a word point. -/
theorem cmpW_wordPointL (w : real D .empty ⟶ real D W) :
    cmpW o (B.wordPointL w) = (λ_ (real (fun b => cmp o (D b)) W)).inv ≫
      (cmpW o (U := .empty) w ▷ real (fun b => cmp o (D b)) W) ≫ cmpW o (U := .tensor W W) B.mul := by
  unfold wordPointL
  rw [cmpW_comp Z (U := W) (V := .tensor .empty W) (W := W), cmpW_comp Z (U := .tensor .empty W) (V := .tensor W W)
    (W := W), cmpW_leftUnitor_inv Z, cmpW_whiskerRight]

include Z in
/-- Compression to a corner commutes with right multiplication by a word point. -/
theorem cmpW_wordPointR (w : real D .empty ⟶ real D W) :
    cmpW o (B.wordPointR w) = (ρ_ (real (fun b => cmp o (D b)) W)).inv ≫
      (real (fun b => cmp o (D b)) W ◁ cmpW o (U := .empty) w) ≫ cmpW o (U := .tensor W W) B.mul := by
  unfold wordPointR
  rw [cmpW_comp Z (U := W) (V := .tensor W .empty) (W := W), cmpW_comp Z (U := .tensor W .empty) (V := .tensor W W)
    (W := W), cmpW_rightUnitor_inv, cmpW_whiskerLeft]

/-- **At every simple-unit corner the unit of the algebra is zero or the compression of a central point is the unit
of a diagonal ideal** (Lemma 15.17): the point `w` of the range is central for the letters, its left and right
products agree, it is idempotent, the cabled self-crossing fixes the product on the square of its left product, and
the unit is a map out of `w`. -/
theorem cornerAlgebra_unit_or_pointIdeal (w : real D .empty ⟶ real D W) (hwc : IsCentral Z (U := .empty) (W := W) w)
    (hw : w ≫ B.e = w) (hc : B.wordPointL w = B.wordPointR w) (hxx : w ≫ B.wordPointL w = w)
    (hcomm : (B.wordPointL w ⊗ₘ B.wordPointL w) ≫ Z.crossing W (real D W) ≫ B.mul =
      (B.wordPointL w ⊗ₘ B.wordPointL w) ≫ B.mul)
    (s : real D W ⟶ real D W) (hunit : B.unit = w ≫ s) :
    (B.cornerAlgebra o Z he hm hu).unit = 0 ∨
      ∃ x : 𝟙_ _ ⟶ (B.cornerAlgebra o Z he hm hu).obj,
        ((λ_ (B.cornerAlgebra o Z he hm hu).obj).inv ≫ (x ▷ (B.cornerAlgebra o Z he hm hu).obj) ≫
            (B.cornerAlgebra o Z he hm hu).mul =
          (ρ_ (B.cornerAlgebra o Z he hm hu).obj).inv ≫ ((B.cornerAlgebra o Z he hm hu).obj ◁ x) ≫
            (B.cornerAlgebra o Z he hm hu).mul) ∧
        (x ≫ (λ_ (B.cornerAlgebra o Z he hm hu).obj).inv ≫ (x ▷ (B.cornerAlgebra o Z he hm hu).obj) ≫
          (B.cornerAlgebra o Z he hm hu).mul = x) ∧ x ≠ 0 ∧
        ((algPointMul (B.cornerAlgebra o Z he hm hu) x ⊗ₘ algPointMul (B.cornerAlgebra o Z he hm hu) x) ≫
            (β_ (B.cornerAlgebra o Z he hm hu).obj (B.cornerAlgebra o Z he hm hu).obj).hom ≫
              (B.cornerAlgebra o Z he hm hu).mul =
          (algPointMul (B.cornerAlgebra o Z he hm hu) x ⊗ₘ algPointMul (B.cornerAlgebra o Z he hm hu) x) ≫
            (B.cornerAlgebra o Z he hm hu).mul) := by
  have hz : ∀ (U V : Word Λ), ((0 : (⟨U⟩ : CentralWords (cmpLetters o Z)) ⟶ ⟨V⟩)).hom = 0 := fun U V => rfl
  set Bc := (B.compress (o := o) Z).toCentral (cmpLetters o Z) (isCentral_cmpW Z he) (isCentral_cmpW Z hm)
    (isCentral_cmpW Z hu) with hBc
  let wc : (⟨.empty⟩ : CentralWords (cmpLetters o Z)) ⟶ ⟨W⟩ := ⟨cmpW o (U := .empty) w, isCentral_cmpW Z hwc⟩
  have hwe : wc ≫ Bc.e = wc := by
    apply WideSubcategory.hom_ext
    change cmpW o (U := .empty) w ≫ cmpW o B.e = cmpW o (U := .empty) w
    rw [← cmpW_comp Z, hw]
  by_cases h0 : wc = 0
  · left
    apply DaggerKaroubi.underlying_injective (centralDagger (cmpLetters o Z)).toComplexDagger
    apply WideSubcategory.hom_ext
    have e0 : cmpW o (U := .empty) w = 0 := by
      have e1 := congrArg (fun f => f.hom) h0
      exact e1.trans (hz .empty W)
    change cmpW o (U := .empty) B.unit = ((0 : (⟨.empty⟩ : CentralWords (cmpLetters o Z)) ⟶ ⟨W⟩)).hom
    rw [hz, hunit, cmpW_comp Z (U := .empty) (V := W) (W := W) w s, e0, zero_comp]
    rfl
  · right
    have hc_l : (Bc.pointL wc).hom = cmpW o (B.wordPointL w) := by
      rw [B.cmpW_wordPointL Z o w]
      rfl
    have hcR : (Bc.pointR wc).hom = cmpW o (B.wordPointR w) := by
      rw [B.cmpW_wordPointR Z o w]
      rfl
    have a := Bc.rFrob_pointIdeal wc hwe
      (WideSubcategory.hom_ext _ (by rw [hc_l, hcR, hc]))
      (WideSubcategory.hom_ext _ (by
        change cmpW o (U := .empty) w ≫ (Bc.pointL wc).hom = cmpW o (U := .empty) w
        rw [hc_l, ← cmpW_comp Z, hxx]))
      h0
      (WideSubcategory.hom_ext _ (by
        change ((Bc.pointL wc).hom ⊗ₘ (Bc.pointL wc).hom) ≫
            (cmpLetters o Z).crossing W (real (fun b => cmp o (D b)) W) ≫ cmpW o (U := .tensor W W) B.mul =
          ((Bc.pointL wc).hom ⊗ₘ (Bc.pointL wc).hom) ≫ cmpW o (U := .tensor W W) B.mul
        have h1 : cmpW o (U := .tensor W W) (W := W)
            ((B.wordPointL w ⊗ₘ B.wordPointL w) ≫ Z.crossing W (real D W) ≫ B.mul) =
          cmpW o (U := .tensor W W) (W := W) ((B.wordPointL w ⊗ₘ B.wordPointL w) ≫ B.mul) := by rw [hcomm]
        rw [cmpW_comp Z (U := .tensor W W) (V := .tensor W W) (W := W),
          cmpW_comp Z (U := .tensor W W) (V := .tensor W W) (W := W),
          cmpW_comp Z (U := .tensor W W) (V := .tensor W W) (W := W),
          cmpW_tensorHom Z (U := W) (U' := W) (W := W) (W' := W), ← cmpW_crossing Z] at h1
        rw [hc_l]
        exact h1))
    exact ⟨Bc.rPt wc hwe, a⟩

end RangeFrobenius

end Corners

end SymPlGH.Evaluation.Odd.Structure
