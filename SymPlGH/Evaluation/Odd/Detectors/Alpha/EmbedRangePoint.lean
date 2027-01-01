module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.EmbedRangeFrobenius
public import SymPlGH.Evaluation.Odd.Structure.RangePullPoint

/-!
# A point of a range Frobenius algebra of a one-summand object of the matrix envelope (Section 44)

Section 44 and Lemma 15.17.

For a range Frobenius algebra `B` of `C` on `H` and a point `g` of `H`, the one-block point `unitMap g` of the
one-summand algebra `embedRange B` has the one-block left and right products of `g`
(`embedRange_carrierL`, `embedRange_carrierR`), and **the laws of a central idempotent point with a braided
commutative ideal pass to the one-summand algebra** (`embedRange_pointLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Structure
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

local notation "E" => Mat_.embedding C

/-- `((E).obj X).ι` has exactly one element. -/
local instance uniqueEmbRP (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

/-- `(𝟙_ (Mat_ C)).ι` has exactly one element. -/
local instance uniqueUnitRP : Unique (𝟙_ (Mat_ C)).ι := inferInstanceAs (Unique Unit)

/-- `(X ⊗ Y).ι` has exactly one element. -/
local instance uniqueTensorRP (X Y : Mat_ C) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

variable {H : C} (B : RangeFrobenius d H) (g : 𝟙_ C ⟶ H)

/-- The one-block point of a point. -/
abbrev embPt : 𝟙_ (Mat_ C) ⟶ (E).obj H := unitMap fun _ => g

/-- The embedded point of `g` followed by the embedded projection is the embedded point of `g ≫ e`. -/
theorem embPt_e : embPt g ≫ (embedRange B).e = embPt (g ≫ B.e) := by
  apply Mat_.hom_ext
  intro i j
  simp only [Mat_.comp_apply, Fintype.sum_unique]
  rfl

/-- **The left product by the one-block point is the one-block left product.** -/
theorem embedRange_carrierL :
    RangeFrobenius.carrierL (embedRange B).mul (embPt g) =
      blockMap (X := (E).obj H) (Y := (E).obj H) fun _ _ => RangeFrobenius.carrierL B.mul g := by
  apply Mat_.hom_ext
  intro i j
  unfold RangeFrobenius.carrierL
  simp only [Mat_.comp_apply, Fintype.sum_unique]
  rw [whiskerRight_entry, id_entry, leftUnitor_inv_entry]
  change (λ_ H).inv ≫ (g ⊗ₘ 𝟙 H) ≫ B.mul = (λ_ H).inv ≫ (g ▷ H) ≫ B.mul
  rw [MonoidalCategory.tensorHom_id]

/-- **The right product by the one-block point is the one-block right product.** -/
theorem embedRange_carrierR :
    RangeFrobenius.carrierR (embedRange B).mul (embPt g) =
      blockMap (X := (E).obj H) (Y := (E).obj H) fun _ _ => RangeFrobenius.carrierR B.mul g := by
  apply Mat_.hom_ext
  intro i j
  unfold RangeFrobenius.carrierR
  simp only [Mat_.comp_apply, Fintype.sum_unique]
  rw [whiskerLeft_entry, id_entry, rightUnitor_inv_entry]
  change (ρ_ H).inv ≫ (𝟙 H ⊗ₘ g) ≫ B.mul = (ρ_ H).inv ≫ (H ◁ g) ≫ B.mul
  rw [MonoidalCategory.id_tensorHom]

/-- **The laws of a central idempotent point with a braided commutative ideal pass to the one-summand algebra.** -/
theorem embedRange_pointLaws (hq : g ≫ B.e = g)
    (hc : RangeFrobenius.carrierL B.mul g = RangeFrobenius.carrierR B.mul g)
    (hxx : g ≫ RangeFrobenius.carrierL B.mul g = g) (Xm : (E).obj H ⊗ (E).obj H ⟶ (E).obj H ⊗ (E).obj H)
    (hcomm : (RangeFrobenius.carrierL B.mul g ⊗ₘ RangeFrobenius.carrierL B.mul g) ≫ Xm default default ≫ B.mul =
      (RangeFrobenius.carrierL B.mul g ⊗ₘ RangeFrobenius.carrierL B.mul g) ≫ B.mul)
    (s : H ⟶ H) (hunit : B.unit = g ≫ s) :
    embPt g ≫ (embedRange B).e = embPt g ∧
      RangeFrobenius.carrierL (embedRange B).mul (embPt g) = RangeFrobenius.carrierR (embedRange B).mul (embPt g) ∧
      embPt g ≫ RangeFrobenius.carrierL (embedRange B).mul (embPt g) = embPt g ∧
      (RangeFrobenius.carrierL (embedRange B).mul (embPt g) ⊗ₘ RangeFrobenius.carrierL (embedRange B).mul (embPt g)) ≫
          Xm ≫ (embedRange B).mul =
        (RangeFrobenius.carrierL (embedRange B).mul (embPt g) ⊗ₘ
          RangeFrobenius.carrierL (embedRange B).mul (embPt g)) ≫ (embedRange B).mul ∧
      (embedRange B).unit = embPt g ≫ blockMap (X := (E).obj H) (Y := (E).obj H) (fun _ _ => s) := by
  refine ⟨by rw [embPt_e, hq], ?_, ?_, ?_, ?_⟩
  · rw [embedRange_carrierL, embedRange_carrierR]
    apply Mat_.hom_ext
    intro i j
    exact hc
  · rw [embedRange_carrierL]
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    exact hxx
  · rw [embedRange_carrierL]
    apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    exact hcomm
  · apply Mat_.hom_ext
    intro i j
    simp only [Mat_.comp_apply, Fintype.sum_unique]
    exact hunit

end SymPlGH.Evaluation.Odd.Detectors.Envelope
