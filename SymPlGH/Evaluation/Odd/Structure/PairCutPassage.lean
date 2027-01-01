module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Structure.BlockUnits

/-!
# Cuts carried by a passage conjugated by an inclusion (Lemma 15.17)

Lemma 15.17 (the `Z` controls are kept by the crossings: the passage of a pair through the third letter carries
the position cuts).

A map `T = (ι† ▷ H) ≫ m ≫ (H ◁ ι)` from `(H H) H` to `H (H H)`, a passage `m : R H → H R` of an object `R` conjugated
by a map `ι : R → H H` and its adjoint `ι†`, carries a cut `a ⊗ b` of the pair and a cut `c` of the third letter
(`conj_passage_cut`) when:

* the cut of the pair restricts to `R` (`(a ⊗ b) ≫ ι† = ι† ≫ u` and `u ≫ ι = ι ≫ (a ⊗ b)`);
* the passage is natural for the restricted cut `u` and for the cut `c` of the letter.

Likewise a map `ι† ≫ J ≫ ι` commutes with the cut of the pair when `J` commutes with the restricted cut
(`conj_range_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A passage conjugated by an inclusion carries the cuts** (Lemma 15.17): the cut `a ⊗ b` of the pair restricted to
`R` by `u` and the cut `c` of the third letter pass `T = (ι† ▷ H) ≫ m ≫ (H ◁ ι)`. -/
theorem conj_passage_cut {H R : C} (ι : R ⟶ H ⊗ H) (ιd : H ⊗ H ⟶ R) (m : R ⊗ H ⟶ H ⊗ R) (a b c : H ⟶ H)
    (u : R ⟶ R) (hA : (a ⊗ₘ b) ≫ ιd = ιd ≫ u) (hB : u ≫ ι = ι ≫ (a ⊗ₘ b))
    (hu : (u ▷ H) ≫ m = m ≫ (H ◁ u)) (hc : (R ◁ c) ≫ m = m ≫ (c ▷ R)) :
    ((a ⊗ₘ b) ⊗ₘ c) ≫ (ιd ▷ H) ≫ m ≫ (H ◁ ι) = ((ιd ▷ H) ≫ m ≫ (H ◁ ι)) ≫ (c ⊗ₘ (a ⊗ₘ b)) := by
  have e1 : ((a ⊗ₘ b) ⊗ₘ c) ≫ (ιd ▷ H) = (ιd ▷ H) ≫ (u ⊗ₘ c) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hA, Category.comp_id,
      Category.id_comp]
  have e2 : (u ⊗ₘ c) ≫ m = m ≫ (c ⊗ₘ u) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, hc, reassoc_of% hu, MonoidalCategory.tensorHom_def']
  have e3 : (c ⊗ₘ u) ≫ (H ◁ ι) = (H ◁ ι) ≫ (c ⊗ₘ (a ⊗ₘ b)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hB, Category.comp_id,
      Category.id_comp]
  calc ((a ⊗ₘ b) ⊗ₘ c) ≫ (ιd ▷ H) ≫ m ≫ (H ◁ ι)
      = (ιd ▷ H) ≫ (u ⊗ₘ c) ≫ m ≫ (H ◁ ι) := by rw [reassoc_of% e1]
    _ = (ιd ▷ H) ≫ m ≫ (c ⊗ₘ u) ≫ (H ◁ ι) := by rw [reassoc_of% e2]
    _ = ((ιd ▷ H) ≫ m ≫ (H ◁ ι)) ≫ (c ⊗ₘ (a ⊗ₘ b)) := by
        rw [e3]
        simp only [Category.assoc]

/-- **A map conjugated by an inclusion commutes with the cut of the pair** when the cut restricts to the subobject and
the map commutes with the restriction. -/
theorem conj_range_cut {H R : C} (ι : R ⟶ H ⊗ H) (ιd : H ⊗ H ⟶ R) (J : R ⟶ R) (a b : H ⟶ H) (u : R ⟶ R)
    (hA : (a ⊗ₘ b) ≫ ιd = ιd ≫ u) (hB : u ≫ ι = ι ≫ (a ⊗ₘ b)) (hJ : u ≫ J = J ≫ u) :
    (a ⊗ₘ b) ≫ ιd ≫ J ≫ ι = (ιd ≫ J ≫ ι) ≫ (a ⊗ₘ b) := by
  rw [reassoc_of% hA, reassoc_of% hJ, hB]
  simp only [Category.assoc]

/-- **A passage natural for the product and passing a state literally is natural for the multiplication by the
state** (Lemma 15.17: the `Z` controls are kept by the crossings): if the passage `m` of `R` through `H`
passes the product `μ` of `H` factor by factor and passes the state `p` of `H` literally, it is natural for the cut
`λ⁻¹ ≫ (p ▷ H) ≫ μ`. -/
theorem passage_natural_mulState {H R : C} (m : R ⊗ H ⟶ H ⊗ R) (μ : H ⊗ H ⟶ H) (p : 𝟙_ C ⟶ H)
    (hmul : (R ◁ μ) ≫ m = (α_ R H H).inv ≫ (m ▷ H) ≫ (α_ H R H).hom ≫ (H ◁ m) ≫ (α_ H H R).inv ≫ (μ ▷ R))
    (hlit : (ρ_ R).inv ≫ (R ◁ p) ≫ m = (λ_ R).inv ≫ (p ▷ R)) :
    (R ◁ ((λ_ H).inv ≫ (p ▷ H) ≫ μ)) ≫ m = m ≫ (((λ_ H).inv ≫ (p ▷ H) ≫ μ) ▷ R) := by
  have hp : (R ◁ p) ≫ m = (ρ_ R).hom ≫ (λ_ R).inv ≫ (p ▷ R) := by
    rw [← hlit]
    simp only [Iso.hom_inv_id_assoc]
  calc (R ◁ ((λ_ H).inv ≫ (p ▷ H) ≫ μ)) ≫ m
      = (R ◁ (λ_ H).inv) ≫ (R ◁ (p ▷ H)) ≫ (R ◁ μ) ≫ m := by simp only [whiskerLeft_comp, Category.assoc]
    _ = (R ◁ (λ_ H).inv) ≫ (α_ R (𝟙_ C) H).inv ≫ (((R ◁ p) ≫ m) ▷ H) ≫ (α_ H R H).hom ≫ (H ◁ m) ≫
          (α_ H H R).inv ≫ (μ ▷ R) := by
        rw [hmul]
        simp only [comp_whiskerRight, Category.assoc]
        congr 1
        rw [← associator_inv_naturality_middle_assoc]
    _ = (R ◁ (λ_ H).inv) ≫ (α_ R (𝟙_ C) H).inv ≫ (((ρ_ R).hom ≫ (λ_ R).inv) ▷ H) ≫ ((p ▷ R) ▷ H) ≫
          (α_ H R H).hom ≫ (H ◁ m) ≫ (α_ H H R).inv ≫ (μ ▷ R) := by
        rw [hp]
        simp only [comp_whiskerRight, Category.assoc]
    _ = (R ◁ (λ_ H).inv) ≫ (α_ R (𝟙_ C) H).inv ≫ (((ρ_ R).hom ≫ (λ_ R).inv) ▷ H) ≫ (α_ (𝟙_ C) R H).hom ≫
          ((𝟙_ C) ◁ m) ≫ (p ▷ (H ⊗ R)) ≫ (α_ H H R).inv ≫ (μ ▷ R) := by
        congr 3
        rw [associator_naturality_left_assoc, whisker_exchange_assoc]
    _ = m ≫ (λ_ (H ⊗ R)).inv ≫ (p ▷ (H ⊗ R)) ≫ (α_ H H R).inv ≫ (μ ▷ R) := by
        simp only [← Category.assoc]
        congr 3
        simp only [Category.assoc]
        monoidal
    _ = m ≫ (((λ_ H).inv ≫ (p ▷ H) ≫ μ) ▷ R) := by
        congr 1
        simp only [comp_whiskerRight]
        monoidal

/-- **The passage of a pair through the third letter by two crossings carries the cuts** (Lemma 15.17, the form
`T = (T₀ ▷ H) ≫ α ≫ (H ◁ S) ≫ α⁻¹ ≫ (S ▷ H) ≫ α` of the passage of the pair through the third letter): when `T₀`
commutes with the cut `a ⊗ b` of the pair and the crossing `S` exchanges the cuts `a ⊗ c` and `b ⊗ c`. -/
theorem pairCross_cut {H : C} (T₀ S : H ⊗ H ⟶ H ⊗ H) (a b c : H ⟶ H) (hT₀ : (a ⊗ₘ b) ≫ T₀ = T₀ ≫ (a ⊗ₘ b))
    (hac : (a ⊗ₘ c) ≫ S = S ≫ (c ⊗ₘ a)) (hbc : (b ⊗ₘ c) ≫ S = S ≫ (c ⊗ₘ b)) :
    ((a ⊗ₘ b) ⊗ₘ c) ≫ (T₀ ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ S) ≫ (α_ H H H).inv ≫ (S ▷ H) ≫ (α_ H H H).hom =
      ((T₀ ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ S) ≫ (α_ H H H).inv ≫ (S ▷ H) ≫ (α_ H H H).hom) ≫
        (c ⊗ₘ (a ⊗ₘ b)) := by
  have s1 : ((a ⊗ₘ b) ⊗ₘ c) ≫ (T₀ ▷ H) = (T₀ ▷ H) ≫ ((a ⊗ₘ b) ⊗ₘ c) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hT₀, Category.comp_id,
      Category.id_comp]
  have s3 : (a ⊗ₘ (b ⊗ₘ c)) ≫ (H ◁ S) = (H ◁ S) ≫ (a ⊗ₘ (c ⊗ₘ b)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hbc, Category.comp_id,
      Category.id_comp]
  have s5 : ((a ⊗ₘ c) ⊗ₘ b) ≫ (S ▷ H) = (S ▷ H) ≫ ((c ⊗ₘ a) ⊗ₘ b) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hac, Category.comp_id,
      Category.id_comp]
  rw [reassoc_of% s1, associator_naturality_assoc, reassoc_of% s3, associator_inv_naturality_assoc,
    reassoc_of% s5, associator_naturality]
  simp only [Category.assoc]

/-- **A range `(Λ ⊗ Λ) ≫ T₀` commutes with the cut of a pair** when `Λ` commutes with each cut and `T₀` with the cut
of the pair. -/
theorem lambdaT0_cut {H : C} (Λ : H ⟶ H) (T₀ : H ⊗ H ⟶ H ⊗ H) (a b : H ⟶ H) (ha : a ≫ Λ = Λ ≫ a)
    (hb : b ≫ Λ = Λ ≫ b) (hT₀ : (a ⊗ₘ b) ≫ T₀ = T₀ ≫ (a ⊗ₘ b)) :
    (a ⊗ₘ b) ≫ (Λ ⊗ₘ Λ) ≫ T₀ = ((Λ ⊗ₘ Λ) ≫ T₀) ≫ (a ⊗ₘ b) := by
  rw [← Category.assoc, tensorHom_comp_tensorHom, ha, hb, ← tensorHom_comp_tensorHom, Category.assoc, hT₀,
    Category.assoc]

/-- **A range `(Λ ⊗ Λ) ≫ T₀` commutes with a cut of the first letter** when `Λ` commutes with the cut and `T₀` with
the cut beside the identity. -/
theorem lambdaT0_whiskerRight {H : C} (Λ : H ⟶ H) (T₀ : H ⊗ H ⟶ H ⊗ H) (a : H ⟶ H) (ha : a ≫ Λ = Λ ≫ a)
    (hT₀ : (a ▷ H) ≫ T₀ = T₀ ≫ (a ▷ H)) :
    (a ▷ H) ≫ (Λ ⊗ₘ Λ) ≫ T₀ = ((Λ ⊗ₘ Λ) ≫ T₀) ≫ (a ▷ H) := by
  have e : (a ▷ H) ≫ (Λ ⊗ₘ Λ) = (Λ ⊗ₘ Λ) ≫ (a ▷ H) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ha, Category.id_comp,
      Category.comp_id]
  rw [reassoc_of% e, hT₀, Category.assoc]

section Blocks

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **Two block cuts are exchanged by the self-passage of the host** (Lemma 15.17, the laws `self_left`,
`self_right` of the block units): `(Q_i ⊗ Q_j) ≫ σ = σ ≫ (Q_j ⊗ Q_i)`. -/
theorem RangeCentre.BlockUnits.Q_tensor_self {D : MonoidalDagger C} {H : C} {B : RangeCentre D H} {ι : Type}
    {z : 𝟙_ C ⟶ 𝟙_ C} (P : B.BlockUnits ι z) (i j : ι) :
    (P.Q i ⊗ₘ P.Q j) ≫ B.self = B.self ≫ (P.Q j ⊗ₘ P.Q i) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, P.Q_self_right j, reassoc_of% (P.Q_self_left i),
    ← MonoidalCategory.tensorHom_def']

end Blocks

end SymPlGH.Evaluation.Odd.Structure
