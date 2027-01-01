module

public import SymPlGH.Evaluation.Odd.Fine.PresentedLambda

/-!
# The shape of the projection onto the crossed commutant through a vacuum of isometric letters (Lemma 15.17)

Lemma 15.17 (the loop projection `x ↦ w₁ · κ(w₂ ⊗ x)`, made of the separability tensor,
the two actions and the passage).

* `passTensorLeftCoord_conj`, `passCableCoord_conj`: the passage maps of a tensor and of a cable are natural for maps
  of the passing letters (the cable when the projection `u^* u` passes the second passage);
* `loopShape`: the loop projection `x ↦ w₁ · κ(w₂ ⊗ x)` of a vacuum `e` with the unscaled restricted product and the
  host unit;
* `lambdaShape_eq_loopShape`: **the shape `lambdaShape` with the vacuum `e = u^* u` and the passage of the letters
  `u` of the vacuum conjugated back to the host is the loop projection `loopShape` of the passage of the host**,
  when the passages of the letters are `(u ⊗ 1) τ (1 ⊗ u^*)` and the vacuum passes the passages through the second
  letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory

universe u v

section Natural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The passage map of a tensor is natural for maps of the two passing letters.** -/
theorem passTensorLeftCoord_conj {A A' B B' Z : C} (f : A' ⟶ A) (g : B' ⟶ B) (f' : A ⟶ A') (g' : B ⟶ B')
    (T₁ : A ⊗ Z ⟶ Z ⊗ A) (T₂ : B ⊗ Z ⟶ Z ⊗ B) :
    passTensorLeftCoord ((f ▷ Z) ≫ T₁ ≫ (Z ◁ f')) ((g ▷ Z) ≫ T₂ ≫ (Z ◁ g')) =
      ((f ⊗ₘ g) ▷ Z) ≫ passTensorLeftCoord T₁ T₂ ≫ (Z ◁ (f' ⊗ₘ g')) := by
  unfold passTensorLeftCoord
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, ← associator_naturality_left_assoc]
  monoidal

/-- **The cable of two passage maps is natural for a map `u` of the passing letter and a map `u'` back**, when the
composite `u' u` passes the second passage and is absorbed by `u'`. -/
theorem passCableCoord_conj {A A' Z₁ Z₂ : C} (u : A' ⟶ A) (u' : A ⟶ A') (T₁ : A ⊗ Z₁ ⟶ Z₁ ⊗ A)
    (T₂ : A ⊗ Z₂ ⟶ Z₂ ⊗ A) (hE : ((u' ≫ u) ▷ Z₂) ≫ T₂ = T₂ ≫ (Z₂ ◁ (u' ≫ u))) (hu : (u' ≫ u) ≫ u' = u') :
    passCableCoord ((u ▷ Z₁) ≫ T₁ ≫ (Z₁ ◁ u')) ((u ▷ Z₂) ≫ T₂ ≫ (Z₂ ◁ u')) =
      (u ▷ (Z₁ ⊗ Z₂)) ≫ passCableCoord T₁ T₂ ≫ ((Z₁ ⊗ Z₂) ◁ u') := by
  have key : Z₁ ◁ (u' ▷ Z₂) ≫ Z₁ ◁ (u ▷ Z₂) ≫ Z₁ ◁ T₂ ≫ Z₁ ◁ (Z₂ ◁ u') = Z₁ ◁ T₂ ≫ Z₁ ◁ (Z₂ ◁ u') := by
    simp only [← MonoidalCategory.whiskerLeft_comp]
    congr 1
    rw [← comp_whiskerRight_assoc, reassoc_of% hE, ← MonoidalCategory.whiskerLeft_comp, hu]
  unfold passCableCoord
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, reassoc_of% key]
  monoidal

end Natural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **The loop projection of a vacuum** `x ↦ w₁ · κ(w₂ ⊗ x)` (Lemma 15.17) with the unscaled restricted product
`(e ⊗ e) μ e` and the host unit `η`, the second leg passing by `cab`. -/
abbrev loopShape {X : C} (η : 𝟙_ C ⟶ X) (e : X ⟶ X) (μ : X ⊗ X ⟶ X) (cab : X ⊗ X ⟶ X ⊗ X) : X ⟶ X :=
  (λ_ X).inv ≫ ((η ≫ d.adjoint ((e ⊗ₘ e) ≫ μ ≫ e)) ▷ X) ≫ (α_ X X X).hom ≫
    (X ◁ (((e ⊗ₘ 𝟙 X) ≫ cab) ≫ ((𝟙 X ⊗ₘ e) ≫ μ))) ≫ ((e ⊗ₘ 𝟙 X) ≫ μ)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem adjoint_tensorHom_loop {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft,
    MonoidalCategory.tensorHom_def']

/-- **`lambdaShape` through a vacuum of isometric letters is the loop projection of the passage of the host**
(Lemma 15.17): with `e = u^* u` for `u = u_t ⊗ u_f`, the passages `(u_x ⊗ 1) τ_(xc) (1 ⊗ u_x^*)` of the letters,
cabled and conjugated back to the host, give `c` times the loop projection of the cable of the `τ_(xc)`, when the
vacuum of each letter passes its passage through the second letter. -/
theorem lambdaShape_eq_loopShape {Xt Xf Yt Yf : C} (ut : Yt ⟶ Xt) (uf : Yf ⟶ Xf)
    (hut : ut ≫ d.adjoint ut = 𝟙 Yt) (huf : uf ≫ d.adjoint uf = 𝟙 Yf)
    (τtt : Xt ⊗ Xt ⟶ Xt ⊗ Xt) (τtf : Xt ⊗ Xf ⟶ Xf ⊗ Xt) (τft : Xf ⊗ Xt ⟶ Xt ⊗ Xf) (τff : Xf ⊗ Xf ⟶ Xf ⊗ Xf)
    (htf : ((d.adjoint ut ≫ ut) ▷ Xf) ≫ τtf = τtf ≫ (Xf ◁ (d.adjoint ut ≫ ut)))
    (hff : ((d.adjoint uf ≫ uf) ▷ Xf) ≫ τff = τff ≫ (Xf ◁ (d.adjoint uf ≫ uf)))
    (c : ℂ) (η : 𝟙_ C ⟶ Xt ⊗ Xf) (μ : (Xt ⊗ Xf) ⊗ (Xt ⊗ Xf) ⟶ Xt ⊗ Xf) :
    lambdaShape c η ((d.adjoint ut ≫ ut) ⊗ₘ (d.adjoint uf ≫ uf)) μ (d.adjoint μ)
        ((d.adjoint (ut ⊗ₘ uf) ▷ (Xt ⊗ Xf)) ≫
          passTensorLeftCoord (passCableCoord ((ut ▷ Xt) ≫ τtt ≫ (Xt ◁ d.adjoint ut))
              ((ut ▷ Xf) ≫ τtf ≫ (Xf ◁ d.adjoint ut)))
            (passCableCoord ((uf ▷ Xt) ≫ τft ≫ (Xt ◁ d.adjoint uf)) ((uf ▷ Xf) ≫ τff ≫ (Xf ◁ d.adjoint uf))) ≫
          ((Xt ⊗ Xf) ◁ (ut ⊗ₘ uf))) =
      c • loopShape d η ((d.adjoint ut ≫ ut) ⊗ₘ (d.adjoint uf ≫ uf)) μ
        (passTensorLeftCoord (passCableCoord τtt τtf) (passCableCoord τft τff)) := by
  have aut : (d.adjoint ut ≫ ut) ≫ d.adjoint ut = d.adjoint ut := by rw [Category.assoc, hut, Category.comp_id]
  have auf : (d.adjoint uf ≫ uf) ≫ d.adjoint uf = d.adjoint uf := by rw [Category.assoc, huf, Category.comp_id]
  set E := (d.adjoint ut ≫ ut) ⊗ₘ (d.adjoint uf ≫ uf) with hEdef
  have hEi : E ≫ E = E := by
    rw [hEdef, MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, reassoc_of% hut, Category.assoc,
      reassoc_of% huf]
  have hEa : d.adjoint E = E := by
    rw [hEdef, adjoint_tensorHom_loop, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_adjoint]
  have hl : (d.adjoint (ut ⊗ₘ uf) ▷ (Xt ⊗ Xf)) ≫ ((ut ⊗ₘ uf) ▷ (Xt ⊗ Xf)) = E ▷ (Xt ⊗ Xf) := by
    rw [← comp_whiskerRight, adjoint_tensorHom_loop, MonoidalCategory.tensorHom_comp_tensorHom]
  have hr : ((Xt ⊗ Xf) ◁ (d.adjoint ut ⊗ₘ d.adjoint uf)) ≫ ((Xt ⊗ Xf) ◁ (ut ⊗ₘ uf)) = (Xt ⊗ Xf) ◁ E := by
    rw [← MonoidalCategory.whiskerLeft_comp, MonoidalCategory.tensorHom_comp_tensorHom]
  have hrE : ((Xt ⊗ Xf) ◁ E) ≫ ((Xt ⊗ Xf) ◁ E) = (Xt ⊗ Xf) ◁ E := by
    rw [← MonoidalCategory.whiskerLeft_comp, hEi]
  rw [passCableCoord_conj ut (d.adjoint ut) τtt τtf htf aut, passCableCoord_conj uf (d.adjoint uf) τft τff hff auf,
    passTensorLeftCoord_conj]
  unfold lambdaShape loopShape
  congr 1
  rw [d.adjoint_comp, d.adjoint_comp, hEa, adjoint_tensorHom_loop d E E, hEa, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom]
  simp only [Category.assoc]
  rw [reassoc_of% hl, reassoc_of% hr, reassoc_of% hrE]
