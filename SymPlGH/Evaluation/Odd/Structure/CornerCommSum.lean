module

public import SymPlGH.Evaluation.Odd.Structure.CornerCentreReading
public import SymPlGH.Decision.Spaces.Pair.CornerSum

/-!
# Braided commutativity from the corners of a unit split (Lemmas 15.17 and 43.6)

Every block has dimension one, so `J` is even and commutative in `ω`, hence braided commutative
(Lemma 15.17); compression to the corners of the simple units, and the unit splits (Lemma 43.6).

For central letters `Z` of the self-adjoint ranges and an algebra `B` on a word with central structure maps:

* `RangeFrobenius.und_rFrob_braid_mul`: the symmetry of the algebra of a range, followed by its product, has the
  underlying map `β ≫ mul`;
* `RangeFrobenius.cmpW_braid_of_corner`: braided commutativity of the algebra of the corner of `o` is the equality of
  the compressions of `Z.crossing W ≫ mul` and `mul`;
* `eq_of_cmpW`: maps of central words are determined by their compressions to a family of unit projections summing
  to the unit (the compression projection of a central word is the action of the unit projection, and these sum to
  the identity);
* `RangeFrobenius.crossing_mul_of_corners`: **if the algebra of every corner of a family of unit projections summing
  to the unit is braided commutative, the cabled self-crossing of the word fixes the product of `B`.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear Corner.monoidal
  SymPlGH.IdempotentCompletion.symmetric

universe u v

section Symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The symmetry of the algebra of a range, followed by its product**, has the underlying map `β ≫ mul`. -/
theorem RangeFrobenius.und_rFrob_braid_mul {H : C} (B : RangeFrobenius D H) :
    DaggerKaroubi.underlying D.toComplexDagger ((β_ B.rFrob.obj B.rFrob.obj).hom ≫ B.rFrob.mul) =
      (β_ H H).hom ≫ B.mul := by
  change ((B.e ⊗ₘ B.e) ≫ (β_ H H).hom) ≫ B.mul = _
  rw [Category.assoc, BraidedCategory.braiding_naturality_assoc, B.tensor_mul]

end Symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

include Z in
/-- The compression projection of a central word, before a map, through the compressions. -/
theorem cproj_comp_eq_cmpW (o : 𝟙_ C ⟶ 𝟙_ C) [Fact (UnitProj d o)] {U W : Word Λ} (f : real D U ⟶ real D W) :
    cproj o (real D U) ≫ f =
      (DaggerKaroubi.monoidalDagger d).adjoint (wordι o U) ≫ (cmpW o f).hom ≫ wordι o W := by
  rw [cmpW_hom]
  simp only [← Category.assoc]
  rw [wordι_proj Z U]
  simp only [Category.assoc]
  rw [wordι_proj Z W, ← cproj_natural f, ← Category.assoc, cproj_idem]

include Z in
/-- **The compression projections of a central word to a family of unit projections summing to the unit sum to the
identity.** -/
theorem sum_cproj_real {ι : Type} [Fintype ι] (os : ι → (𝟙_ C ⟶ 𝟙_ C)) [hF : ∀ i, Fact (UnitProj d (os i))]
    (hsum : ∑ i, os i = 𝟙 _) (U : Word Λ) : ∑ i, cproj (os i) (real D U) = 𝟙 _ := by
  have e : ∀ i, cproj (os i) (real D U) = lact (unitK d (os i)) (real D U) := fun i => by
    rw [cproj, ← real_central (o := os i) Z U, lact_idem]
  simp only [e]
  rw [← Pair.lact_sum, ← Pair.unitK_sum, hsum]
  have h1 : unitK d (𝟙 (𝟙_ C)) = 𝟙 _ := DaggerKaroubi.underlying_injective _ rfl
  rw [h1]
  simp only [lact, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

include Z in
/-- **Maps of central words are determined by their compressions** to a family of unit projections summing to the
unit. -/
theorem eq_of_cmpW {ι : Type} [Fintype ι] (os : ι → (𝟙_ C ⟶ 𝟙_ C)) [hF : ∀ i, Fact (UnitProj d (os i))]
    (hsum : ∑ i, os i = 𝟙 _) {U W : Word Λ} {f g : real D U ⟶ real D W}
    (h : ∀ i, cmpW (os i) f = cmpW (os i) g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← sum_cproj_real Z os hsum U, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cproj_comp_eq_cmpW Z (os i) f, cproj_comp_eq_cmpW Z (os i) g, h i]

namespace RangeFrobenius

variable {W : Word Λ} (B : RangeFrobenius (DaggerKaroubi.monoidalDagger d) (real D W))
  (he : IsCentral Z B.e) (hm : IsCentral Z (U := .tensor W W) (W := W) B.mul)
  (hu : IsCentral Z (U := .empty) (W := W) B.unit)

/-- **Braided commutativity of the algebra of a corner** is the equality of the compressions of the cabled
self-crossing followed by the product, and of the product. -/
theorem cmpW_braid_of_corner (o : 𝟙_ C ⟶ 𝟙_ C) [Fact (UnitProj d o)]
    (h : (β_ (B.cornerAlgebra o Z he hm hu).obj (B.cornerAlgebra o Z he hm hu).obj).hom ≫
      (B.cornerAlgebra o Z he hm hu).mul = (B.cornerAlgebra o Z he hm hu).mul) :
    cmpW o (U := .tensor W W) (W := W) (Z.crossing W (real D W) ≫ B.mul) = cmpW o (U := .tensor W W) B.mul := by
  have h1 := congrArg (DaggerKaroubi.underlying (centralDagger (cmpLetters o Z)).toComplexDagger) h
  have h2 := RangeFrobenius.und_rFrob_braid_mul ((B.compress (o := o) Z).toCentral (cmpLetters o Z)
    (isCentral_cmpW Z he) (isCentral_cmpW Z hm) (isCentral_cmpW Z hu))
  have h3 := congrArg (fun x => x.hom) (h2.symm.trans h1)
  have h4 : (cmpLetters o Z).crossing W (real (fun b => cmp o (D b)) W) ≫ cmpW o (U := .tensor W W) (W := W) B.mul =
      cmpW o (U := .tensor W W) (W := W) B.mul := h3
  rw [cmpW_crossing Z] at h4
  rw [cmpW_comp Z (U := .tensor W W) (V := .tensor W W) (W := W)]
  exact h4

/-- **If the algebra of every corner of a family of unit projections summing to the unit is braided commutative,
the cabled self-crossing of the word fixes the product** (Lemma 15.17). -/
theorem crossing_mul_of_corners {ι : Type} [Fintype ι] (os : ι → (𝟙_ C ⟶ 𝟙_ C))
    [hF : ∀ i, Fact (UnitProj d (os i))] (hsum : ∑ i, os i = 𝟙 _)
    (h : ∀ i, (β_ (B.cornerAlgebra (os i) Z he hm hu).obj (B.cornerAlgebra (os i) Z he hm hu).obj).hom ≫
      (B.cornerAlgebra (os i) Z he hm hu).mul = (B.cornerAlgebra (os i) Z he hm hu).mul) :
    Z.crossing W (real D W) ≫ B.mul = B.mul :=
  eq_of_cmpW Z os hsum fun i => B.cmpW_braid_of_corner Z he hm hu (os i) (h i)

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
