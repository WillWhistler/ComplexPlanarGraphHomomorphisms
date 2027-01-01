module

public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation
public import SymPlGH.Evaluation.Odd.Chains.PaddingTwo

/-!
# The padding changes carry the unit of the probe to the unit of the cut (Lemma 15.16)

Lemma 15.16 and its padding (the presentations through the Morita factor `χ` and its mate
`χ'`), with the proof of Lemma 15.16 (`η_P := cancel (χ (η_D ⊗ 1_M))`: the Morita factor carries the unit of `D`
to the unit of `P`; the mate of `χ` through `Mᵛ`).

* `padLeftMap_unit`: if `χ (η_D ⊗ 1_M) = 1_M ⊗ η_X`, the left padding change carries the padded unit of the probe
  `1_M (η_X ⊗ 1_A) 1_H` to the unit of `D` beside the padded object;
* `padRightMap_unit`: the mirror through `χ' : H ⊗ D → X ⊗ H` with `χ'(1_H ⊗ η_D) = η_X ⊗ 1_H`;
* `padMaps_unitPass`: if `D` passes a state `u` of `M H` through `χ` and `χ'` as through the unit, the padding changes
  and the padded passage through the unit move `D` across the padded state `u` as the unitors do;
* `evMate_unit`: the mate `χ'` of `χ` along the evaluation and the unit of `E = M Mᵛ` carries the unit as `χ` does,
  by the snake of `Mᵛ`;
* `unit_pass_chiL`: the cut passes the unit of `E` through `χ` and its mate, by the unit flip of the host passage;
* `padRightMap₂_state`: if the inverse cable of `χ'` moves `H` across a state `c_X` of `X ⊗ X` to a state `c_D` of
  `D ⊗ D` beside `H`, the two-letter right padding change carries the padded `c_X` to `1 ⊗ c_D`;
* `cup_passCable`, `cup_mateCable`: the cable of `χ` carries the Frobenius cup of the cut to that of the descended
  probe beside `M`, and the inverse cable of `χ' = evMate χ` carries the cup of the probe back to that of the cut
  beside `Mᵛ` (Lemma 15.16: the structure of `P` is transported from `D`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C) {D M H X : C}

/-- **The left padding change carries the padded unit of the probe to the unit of `D`** (the proof of Lemma 15.16 and
its padding). -/
theorem padLeftMap_unit (χ : D ⊗ M ⟶ M ⊗ X) (hχ : χ ≫ d.adjoint χ = 𝟙 _) (ηD : 𝟙_ C ⟶ D) (ηX : 𝟙_ C ⟶ X)
    (hunit : (ρ_ M).hom ≫ (λ_ M).inv ≫ (ηD ▷ M) ≫ χ = M ◁ ηX) (A H : C) :
    ((M ◁ ((λ_ A).inv ≫ (ηX ▷ A))) ▷ H) ≫ padLeftMap d χ A H =
      (λ_ ((M ⊗ A) ⊗ H)).inv ≫ (ηD ▷ ((M ⊗ A) ⊗ H)) := by
  have h2 : (M ◁ ηX) ≫ d.adjoint χ = (ρ_ M).hom ≫ (λ_ M).inv ≫ (ηD ▷ M) := by
    rw [← hunit]
    simp only [Category.assoc, hχ, Category.comp_id]
  calc ((M ◁ ((λ_ A).inv ≫ (ηX ▷ A))) ▷ H) ≫ padLeftMap d χ A H
      = 𝟙 _ ⊗≫ (((M ◁ ηX) ≫ d.adjoint χ) ▷ A) ▷ H ⊗≫ 𝟙 _ := by
        unfold padLeftMap
        monoidal
    _ = _ := by
        rw [h2]
        monoidal

/-- **The right padding change carries the padded unit of the probe to the unit of `D`** (the proof of Lemma 15.16 and
its padding). -/
theorem padRightMap_unit (χ' : H ⊗ D ⟶ X ⊗ H) (hχ' : χ' ≫ d.adjoint χ' = 𝟙 _) (ηD : 𝟙_ C ⟶ D)
    (ηX : 𝟙_ C ⟶ X) (hunit : (λ_ H).hom ≫ (ρ_ H).inv ≫ (H ◁ ηD) ≫ χ' = ηX ▷ H) (M A : C) :
    ((M ◁ ((ρ_ A).inv ≫ (A ◁ ηX))) ▷ H) ≫ padRightMap d χ' M A =
      (ρ_ ((M ⊗ A) ⊗ H)).inv ≫ (((M ⊗ A) ⊗ H) ◁ ηD) := by
  have h2 : (ηX ▷ H) ≫ d.adjoint χ' = (λ_ H).hom ≫ (ρ_ H).inv ≫ (H ◁ ηD) := by
    rw [← hunit]
    simp only [Category.assoc, hχ', Category.comp_id]
  calc ((M ◁ ((ρ_ A).inv ≫ (A ◁ ηX))) ▷ H) ≫ padRightMap d χ' M A
      = 𝟙 _ ⊗≫ (M ⊗ A) ◁ ((ηX ▷ H) ≫ d.adjoint χ') ⊗≫ 𝟙 _ := by
        unfold padRightMap
        monoidal
    _ = _ := by
        rw [h2]
        monoidal

/-- **The padding changes pass the cut across a state of the pads as the passages do** (the padding of Lemma 15.16:
the unit flip of the old passage): if moving `D` across a state `u` of `M H` by `χ` on `M` and the inverse of `χ'`
on `H`
is the unit flip `u ⊗ 1_D` (`hu`), then the inverse left change, the padded passage through the unit and the right
change move `D` across the padded state `u` as the unitors do. -/
theorem padMaps_unitPass (χ : D ⊗ M ⟶ M ⊗ X) (χ' : H ⊗ D ⟶ X ⊗ H) (u : 𝟙_ C ⟶ M ⊗ H)
    (hu : (ρ_ D).inv ≫ (D ◁ u) ≫ (α_ D M H).inv ≫ (χ ▷ H) ≫ (α_ M X H).hom ≫ (M ◁ d.adjoint χ') =
      (λ_ D).inv ≫ (u ▷ D) ≫ (α_ M H D).hom) :
    (D ◁ (u ≫ ((ρ_ M).inv ▷ H))) ≫ d.adjoint (padLeftMap d χ (𝟙_ C) H) ≫
        ((M ◁ ((ρ_ X).hom ≫ (λ_ X).inv)) ▷ H) ≫ padRightMap d χ' M (𝟙_ C) =
      ((ρ_ D).hom ≫ (λ_ D).inv) ≫ ((u ≫ ((ρ_ M).inv ▷ H)) ▷ D) := by
  calc (D ◁ (u ≫ ((ρ_ M).inv ▷ H))) ≫ d.adjoint (padLeftMap d χ (𝟙_ C) H) ≫
        ((M ◁ ((ρ_ X).hom ≫ (λ_ X).inv)) ▷ H) ≫ padRightMap d χ' M (𝟙_ C)
      = 𝟙 _ ⊗≫ D ◁ u ⊗≫ χ ▷ H ⊗≫ M ◁ d.adjoint χ' ⊗≫ 𝟙 _ := by
        rw [adjoint_padLeftMap]
        unfold padRightMap
        monoidal
    _ = (ρ_ D).hom ≫ ((ρ_ D).inv ≫ (D ◁ u) ≫ (α_ D M H).inv ≫ (χ ▷ H) ≫ (α_ M X H).hom ≫
          (M ◁ d.adjoint χ')) ⊗≫ 𝟙 _ := by
        monoidal
    _ = (ρ_ D).hom ≫ ((λ_ D).inv ≫ (u ▷ D) ≫ (α_ M H D).hom) ⊗≫ 𝟙 _ := by
        rw [hu]
    _ = ((ρ_ D).hom ≫ (λ_ D).inv) ≫ ((u ≫ ((ρ_ M).inv ▷ H)) ▷ D) := by
        monoidal

/-- **The two-letter right padding change carries a padded state of the probe letters to a state of the cut
letters** (the padding of Lemma 15.16, for a state of `X ⊗ X`): if moving `H` across a state `c_X` of `X ⊗ X` by
the
inverse cable of `χ'` gives the state `c_D` of `D ⊗ D` beside `H` (`hc`), the right change carries
`1_M (1_W ⊗ c_X) 1_H` to `1 ⊗ c_D`. -/
theorem padRightMap₂_state (χ' : H ⊗ D ⟶ X ⊗ H) (cX : 𝟙_ C ⟶ X ⊗ X) (cD : 𝟙_ C ⟶ D ⊗ D)
    (hc : (λ_ H).inv ≫ (cX ▷ H) ≫ d.adjoint (mateCable χ' χ') = (ρ_ H).inv ≫ (H ◁ cD)) (M W : C) :
    ((M ◁ ((ρ_ W).inv ≫ (W ◁ cX))) ▷ H) ≫ padRightMap₂ d χ' M W =
      (ρ_ ((M ⊗ W) ⊗ H)).inv ≫ (((M ⊗ W) ⊗ H) ◁ cD) ≫ (α_ ((M ⊗ W) ⊗ H) D D).inv := by
  rw [padRightMap₂_eq]
  calc ((M ◁ ((ρ_ W).inv ≫ (W ◁ cX))) ▷ H) ≫ (α_ M (W ⊗ (X ⊗ X)) H).hom ≫ (M ◁ (α_ W (X ⊗ X) H).hom) ≫
        (α_ M W ((X ⊗ X) ⊗ H)).inv ≫ ((M ⊗ W) ◁ d.adjoint (mateCable χ' χ')) ≫
        (α_ (M ⊗ W) H (D ⊗ D)).inv ≫ (α_ ((M ⊗ W) ⊗ H) D D).inv
      = 𝟙 _ ⊗≫ (M ⊗ W) ◁ ((λ_ H).inv ≫ (cX ▷ H) ≫ d.adjoint (mateCable χ' χ')) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (M ⊗ W) ◁ ((ρ_ H).inv ≫ (H ◁ cD)) ⊗≫ 𝟙 _ := by
        rw [hc]
    _ = (ρ_ ((M ⊗ W) ⊗ H)).inv ≫ (((M ⊗ W) ⊗ H) ◁ cD) ≫ (α_ ((M ⊗ W) ⊗ H) D D).inv := by
        monoidal

variable {d} {A : EndAlgebra d}

/-- **The mate of a passage through `M` carries the unit as the passage does** (Lemma 15.16, by the snake of `Mᵛ`): if
`r (η_Y ⊗ 1_M) = 1_M ⊗ η_Y'`, then `evMate r (1_(Mᵛ) ⊗ η_Y) = η_Y' ⊗ 1_(Mᵛ)`. -/
theorem evMate_unit {Y Y' : C} (r : Y ⊗ A.M ⟶ A.M ⊗ Y') (ηY : 𝟙_ C ⟶ Y) (ηY' : 𝟙_ C ⟶ Y')
    (hunit : (ρ_ A.M).hom ≫ (λ_ A.M).inv ≫ (ηY ▷ A.M) ≫ r = A.M ◁ ηY') (hsd : A.SnakeDual) :
    (λ_ A.Md).hom ≫ (ρ_ A.Md).inv ≫ (A.Md ◁ ηY) ≫ evMate r = ηY' ▷ A.Md := by
  have h1 : (ηY ▷ A.M) ≫ r = (λ_ A.M).hom ≫ (ρ_ A.M).inv ≫ (A.M ◁ ηY') := by
    rw [← hunit]
    simp
  have hs : (ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom =
      𝟙 A.Md := hsd
  calc (λ_ A.Md).hom ≫ (ρ_ A.Md).inv ≫ (A.Md ◁ ηY) ≫ evMate r
      = 𝟙 _ ⊗≫ ((A.Md ◁ ηY) ▷ 𝟙_ C ≫ (A.Md ⊗ Y) ◁ A.unit) ⊗≫ A.Md ◁ r ▷ A.Md ⊗≫ (A.ev ▷ Y') ▷ A.Md ⊗≫
          𝟙 _ := by
        unfold evMate
        monoidal
    _ = 𝟙 _ ⊗≫ A.Md ◁ A.unit ⊗≫ A.Md ◁ ((ηY ▷ A.M) ≫ r) ▷ A.Md ⊗≫ (A.ev ▷ Y') ▷ A.Md ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ A.Md ◁ A.unit ⊗≫ ((A.Md ⊗ A.M) ◁ ηY' ≫ A.ev ▷ Y') ▷ A.Md ⊗≫ 𝟙 _ := by
        rw [h1]
        monoidal
    _ = 𝟙 _ ⊗≫ A.Md ◁ A.unit ⊗≫ (A.ev ▷ 𝟙_ C ≫ 𝟙_ C ◁ ηY') ▷ A.Md ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (λ_ A.Md).hom ≫ ((ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫
          (λ_ A.Md).hom) ≫ (λ_ A.Md).inv ≫ ηY' ▷ A.Md := by
        monoidal
    _ = ηY' ▷ A.Md := by
        rw [hs, Category.id_comp, Iso.hom_inv_id_assoc]

variable {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The cut passes the unit of `E = M Mᵛ` through `χ` and its mate** (the padding of Lemma 15.16: every transparent
state `pK → Z_T` passes literally at its value on the unit of `pK`, by the unit flip of the old passage): moving
`D` across the unit of `E` by `χ` on `M` and the inverse of `χ' = evMate χ` on `Mᵛ` is the unit flip of the host
passage `c` (`chi_cable`, the unitarity of `c` and of `χ'`). -/
theorem unit_pass_chiL (hsd : A.SnakeDual) (he : A.EvNorm) :
    (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ A.unit) ≫ (α_ X.DF.obj A.M A.Md).inv ≫ (X.chiL ▷ A.Md) ≫
        (α_ A.M X.P A.Md).hom ≫ (A.M ◁ d.adjoint (evMate X.chiL)) =
      (λ_ X.DF.obj).inv ≫ (A.unit ▷ X.DF.obj) ≫ (α_ A.M A.Md X.DF.obj).hom := by
  have key := chi_cable X hsd
  have hu := (evMate_chi_unitary X hsd he).1
  have h1 : X.c.map ≫ (α_ X.DF.obj A.M A.Md).inv ≫ (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom ≫
      (A.M ◁ d.adjoint (evMate X.chiL)) = (α_ A.M A.Md X.DF.obj).hom := by
    calc X.c.map ≫ (α_ X.DF.obj A.M A.Md).inv ≫ (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom ≫
          (A.M ◁ d.adjoint (evMate X.chiL))
        = (X.c.map ≫ (α_ X.DF.obj A.M A.Md).inv ≫ (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom) ≫
          (A.M ◁ d.adjoint (evMate X.chiL)) := by simp only [Category.assoc]
      _ = (α_ A.M A.Md X.DF.obj).hom ≫ (A.M ◁ (evMate X.chiL ≫ d.adjoint (evMate X.chiL))) := by
          rw [key, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      _ = (α_ A.M A.Md X.DF.obj).hom := by
          rw [hu, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hflip : (λ_ X.DF.obj).inv ≫ (A.unit ▷ X.DF.obj) ≫ X.c.map = (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ A.unit) :=
    X.c_unit
  calc (ρ_ X.DF.obj).inv ≫ (X.DF.obj ◁ A.unit) ≫ (α_ X.DF.obj A.M A.Md).inv ≫ (X.chiL ▷ A.Md) ≫
        (α_ A.M X.P A.Md).hom ≫ (A.M ◁ d.adjoint (evMate X.chiL))
      = ((λ_ X.DF.obj).inv ≫ (A.unit ▷ X.DF.obj) ≫ X.c.map) ≫ (α_ X.DF.obj A.M A.Md).inv ≫
          (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom ≫ (A.M ◁ d.adjoint (evMate X.chiL)) := by
        rw [hflip]
        simp only [Category.assoc]
    _ = (λ_ X.DF.obj).inv ≫ (A.unit ▷ X.DF.obj) ≫ (α_ A.M A.Md X.DF.obj).hom := by
        simp only [Category.assoc]
        rw [h1]

/-- **The cable of `χ` carries the cup of the cut to the cup of the descended probe** (Lemma 15.16: the Frobenius
structure of `P` is transported from `D` along `χ`): `M` moved across the cup `δ_D η_D` of `D` by `χ` twice is the
cup `δ_P η_P` of `P` beside `M`. -/
theorem cup_passCable (he : A.EvNorm) :
    (λ_ A.M).inv ≫ ((X.DF.unit ≫ d.adjoint X.DF.mul) ▷ A.M) ≫ passCable X.chiL X.chiL =
      (ρ_ A.M).inv ≫ (A.M ◁ (X.unitP ≫ d.adjoint X.mulP)) := by
  have hadj : d.adjoint X.mulPhiL = d.adjoint X.chiL ≫ (d.adjoint X.DF.mul ▷ A.M) ≫
      (α_ X.DF.obj X.DF.obj A.M).hom ≫ (X.DF.obj ◁ X.chiL) ≫ (α_ X.DF.obj A.M X.P).inv ≫ (X.chiL ▷ X.P) ≫
      (α_ A.M X.P X.P).hom := by
    simp only [EndAlgebra.FrobeniusProbe.mulPhiL, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft,
      d.adjoint_associator, adjoint_associator_inv, d.adjoint_adjoint, Category.assoc]
  rw [MonoidalCategory.whiskerLeft_comp, ← d.adjoint_whiskerLeft, X.whiskerLeft_mulPL he, X.whiskerLeft_unitPL he,
    hadj, EndAlgebra.FrobeniusProbe.unitPhiL]
  simp only [passCable, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% X.chiL_unitary.1]

/-- **The inverse cable of the mate of `χ` carries the cup of the descended probe to the cup of the cut**
(Lemma 15.16, by the snake of `Mᵛ`): `Mᵛ` moved across the cup of `P` by the inverse of `χ' = evMate χ` twice is the
cup of `D` beside `Mᵛ`. -/
theorem cup_mateCable (he : A.EvNorm) (hsd : A.SnakeDual) :
    (λ_ A.Md).inv ≫ ((X.unitP ≫ d.adjoint X.mulP) ▷ A.Md) ≫
        d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL)) =
      (ρ_ A.Md).inv ≫ (A.Md ◁ (X.DF.unit ≫ d.adjoint X.DF.mul)) := by
  have hunit : (ρ_ A.M).hom ≫ (λ_ A.M).inv ≫ ((X.DF.unit ≫ d.adjoint X.DF.mul) ▷ A.M) ≫
      passCable X.chiL X.chiL = A.M ◁ (X.unitP ≫ d.adjoint X.mulP) := by
    rw [cup_passCable X he, Iso.hom_inv_id_assoc]
  have e := evMate_unit (passCable X.chiL X.chiL) (X.DF.unit ≫ d.adjoint X.DF.mul) (X.unitP ≫ d.adjoint X.mulP)
    hunit hsd
  rw [EndAlgebra.evMate_passCable hs hsd] at e
  have u := mateCable_unitary (evMate_chi_unitary X hsd he) (evMate_chi_unitary X hsd he)
  calc (λ_ A.Md).inv ≫ ((X.unitP ≫ d.adjoint X.mulP) ▷ A.Md) ≫
        d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL))
      = (λ_ A.Md).inv ≫ ((λ_ A.Md).hom ≫ (ρ_ A.Md).inv ≫ (A.Md ◁ (X.DF.unit ≫ d.adjoint X.DF.mul)) ≫
          mateCable (evMate X.chiL) (evMate X.chiL)) ≫ d.adjoint (mateCable (evMate X.chiL) (evMate X.chiL)) := by
        rw [e]
    _ = (ρ_ A.Md).inv ≫ (A.Md ◁ (X.DF.unit ≫ d.adjoint X.DF.mul)) := by
        simp only [Category.assoc, u.1, Category.comp_id, Iso.inv_hom_id_assoc]

end SymPlGH.Evaluation.Odd.Chains
