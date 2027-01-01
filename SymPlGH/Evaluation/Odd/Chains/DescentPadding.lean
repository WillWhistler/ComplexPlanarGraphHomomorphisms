module

public import SymPlGH.Evaluation.Odd.Chains.ProbeDescent
public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation

/-!
# The descent through the mate and the padding changes (Lemma 15.16)

See Lemma 15.16 and its proof (on the right the required passage is `chi' : H D -> P H`.
It is the mate of `chi` through `H = M^v`).

* `evMate_comp_right`: the mate through `Mᵛ` is natural on its output;
* `evMate_descend`, `chiAdj_descend`, `evMateAdj_descend`: `χ`, its inverse, the mate `χ'` and its inverse
  intertwine the descent `descend g` of a probe map commuting with the host with the probe map `g`;
* `padLeftMap_probe`, `padRightMap_probe`: the padding changes carry `1_M (g' ⊗ 1_A) 1_H` to `g ⊗ 1`, and
  `1_M (1_A ⊗ g') 1_H` to `1 ⊗ g`, when `χ^*` (resp. `χ'^*`) intertwines `g'` with `g`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section MateDescent

variable {A : EndAlgebra d}

/-- The mate through `Mᵛ` is natural on the output side. -/
theorem evMate_comp_right {Y Y' Y'' : C} (r : Y ⊗ A.M ⟶ A.M ⊗ Y') (h : Y' ⟶ Y'') :
    evMate (A := A) (r ≫ (A.M ◁ h)) = evMate r ≫ (h ▷ A.Md) := by
  have aux : (A.Md ◁ (A.M ◁ h)) ≫ (α_ A.Md A.M Y'').inv ≫ (A.ev ▷ Y'') ≫ (λ_ Y'').hom =
      (α_ A.Md A.M Y').inv ≫ (A.ev ▷ Y') ≫ (λ_ Y').hom ≫ h := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have aux' := congrArg (· ▷ A.Md) aux
  simp only [comp_whiskerRight] at aux'
  unfold evMate
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [aux']

variable {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The mate of `χ` intertwines the descent**: `(1 ⊗ g) χ' = χ' (descend g ⊗ 1)`. -/
theorem evMate_descend (he : A.EvNorm) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    (A.Md ◁ g) ≫ evMate X.chiL = evMate X.chiL ≫ (X.descend g ▷ A.Md) := by
  rw [← evMate_comp_left, X.chi_descend he hg, evMate_comp_right]

/-- **The inverse of `χ` intertwines the descent with the probe map.** -/
theorem chiAdj_descend (he : A.EvNorm) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    (A.M ◁ X.descend g) ≫ d.adjoint X.chiL = d.adjoint X.chiL ≫ (g ▷ A.M) := by
  have c := X.chi_descend he hg
  calc (A.M ◁ X.descend g) ≫ d.adjoint X.chiL
      = (d.adjoint X.chiL ≫ X.chiL) ≫ (A.M ◁ X.descend g) ≫ d.adjoint X.chiL := by
        rw [X.chiL_unitary.2, Category.id_comp]
    _ = d.adjoint X.chiL ≫ ((g ▷ A.M) ≫ X.chiL) ≫ d.adjoint X.chiL := by
        rw [c]; simp only [Category.assoc]
    _ = d.adjoint X.chiL ≫ (g ▷ A.M) := by
        rw [Category.assoc, X.chiL_unitary.1, Category.comp_id]

/-- **The inverse of the mate intertwines the descent with the probe map.** -/
theorem evMateAdj_descend (he : A.EvNorm) (hsd : A.SnakeDual) {g : X.DF.obj ⟶ X.DF.obj}
    (hg : X.HostComm g) :
    (X.descend g ▷ A.Md) ≫ d.adjoint (evMate X.chiL) = d.adjoint (evMate X.chiL) ≫ (A.Md ◁ g) := by
  have c := evMate_descend X he hg
  have u := evMate_chi_unitary X hsd he
  calc (X.descend g ▷ A.Md) ≫ d.adjoint (evMate X.chiL)
      = (d.adjoint (evMate X.chiL) ≫ evMate X.chiL) ≫ (X.descend g ▷ A.Md) ≫
          d.adjoint (evMate X.chiL) := by
        rw [u.2, Category.id_comp]
    _ = d.adjoint (evMate X.chiL) ≫ ((A.Md ◁ g) ≫ evMate X.chiL) ≫ d.adjoint (evMate X.chiL) := by
        rw [c]; simp only [Category.assoc]
    _ = d.adjoint (evMate X.chiL) ≫ (A.Md ◁ g) := by
        rw [Category.assoc, u.1, Category.comp_id]

end MateDescent

section PadMapsDescent

variable {D M H X : C} (d)

/-- The left padding map intertwines the probe maps `g` and `g'` related by the mate of `χ`. -/
theorem padLeftMap_probe (χ : D ⊗ M ⟶ M ⊗ X) {g : D ⟶ D} {g' : X ⟶ X}
    (hc : (M ◁ g') ≫ d.adjoint χ = d.adjoint χ ≫ (g ▷ M)) (A H : C) :
    ((M ◁ (g' ▷ A)) ▷ H) ≫ padLeftMap d χ A H = padLeftMap d χ A H ≫ (g ▷ ((M ⊗ A) ⊗ H)) := by
  have core : (M ◁ (g' ▷ A)) ≫ ((α_ M X A).inv ≫ (d.adjoint χ ▷ A) ≫ (α_ D M A).hom) =
      ((α_ M X A).inv ≫ (d.adjoint χ ▷ A) ≫ (α_ D M A).hom) ≫ (g ▷ (M ⊗ A)) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc,
      associator_naturality_left]
    simp only [Category.assoc]
  unfold padLeftMap
  rw [← comp_whiskerRight_assoc, core, comp_whiskerRight_assoc, associator_naturality_left]
  simp only [Category.assoc]

/-- The right padding map intertwines the probe maps `g` and `g'` related by the mate of `χ'`. -/
theorem padRightMap_probe (χ' : H ⊗ D ⟶ X ⊗ H) {g : D ⟶ D} {g' : X ⟶ X}
    (hc : (g' ▷ H) ≫ d.adjoint χ' = d.adjoint χ' ≫ (H ◁ g)) (M A : C) :
    ((M ◁ (A ◁ g')) ▷ H) ≫ padRightMap d χ' M A = padRightMap d χ' M A ≫ (((M ⊗ A) ⊗ H) ◁ g) := by
  unfold padRightMap
  rw [← comp_whiskerRight_assoc, associator_inv_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hc,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]
  simp only [Category.assoc]

end PadMapsDescent

end SymPlGH.Evaluation.Odd.Chains
