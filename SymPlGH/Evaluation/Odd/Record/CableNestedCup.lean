module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftWords
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHostNatural

/-!
# Cables passing nested cups and cups carried along isometries

Lemma 15.17 (the passage through a fused letter is the transported cable of the passages through
its wire word), Lemma 15.16 (the passages of the host through the cups of the letters), Lemma 13.25 (the nested
cup of a word).

In a monoidal category with an object `H` passing words by cables (`Structure.cab`):

* a cable passing a cup still passes it beside a further passage absorbing the projection (`cab_cup_left`), so a cable
  passing an outer and an inner cup passes the nested cup (`cab_nested_cup`);
* in a monoidal dagger category a passage carried along a map (`passAlong`) enters a cable as the map beside the rest
  of the word and leaves as its adjoint (`cab_passAlong_left`, `cab_passAlong_right`), so a cable of passages carried
  along isometries passes every cup they carry to a cup passed by the cable of the original passages
  (`cab_passAlong_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure (cab)

section Nested

variable {C : Type*} [Category C] [MonoidalCategory C] {H A A' M : C} {E : H ⟶ H}

/-- **A cable passing a cup passes it beside a further passage**: if the cable `Wm` through `M` passes the cup
`η₂ : 𝟙 → M`, leaving `E` behind, and `G` absorbs `E`, the cable of `Wm` and `G` passes `η₂` inserted before `A'`. -/
theorem cab_cup_left {Wm : H ⊗ M ⟶ M ⊗ H} {G : H ⊗ A' ⟶ A' ⊗ H} {η₂ : 𝟙_ C ⟶ M} (hG : E ▷ A' ≫ G = G)
    (h2 : H ◁ η₂ ≫ Wm = (ρ_ H).hom ≫ (λ_ H).inv ≫ (η₂ ⊗ₘ E)) :
    H ◁ ((λ_ A').inv ≫ η₂ ▷ A') ≫ cab Wm G = G ≫ ((λ_ A').inv ≫ η₂ ▷ A') ▷ H := by
  calc H ◁ ((λ_ A').inv ≫ η₂ ▷ A') ≫ cab Wm G
      = H ◁ (λ_ A').inv ≫ (α_ H (𝟙_ C) A').inv ≫ (H ◁ η₂ ≫ Wm) ▷ A' ≫ (α_ M H A').hom ≫ M ◁ G ≫
          (α_ M A' H).inv := by
        unfold cab
        monoidal
    _ = H ◁ (λ_ A').inv ≫ (α_ H (𝟙_ C) A').inv ≫ ((ρ_ H).hom ≫ (λ_ H).inv ≫ (η₂ ▷ H ≫ M ◁ E)) ▷ A' ≫
          (α_ M H A').hom ≫ M ◁ G ≫ (α_ M A' H).inv := by
        rw [h2, MonoidalCategory.tensorHom_def', whisker_exchange]
    _ = H ◁ (λ_ A').inv ≫ (α_ H (𝟙_ C) A').inv ≫ ((ρ_ H).hom ≫ (λ_ H).inv ≫ η₂ ▷ H) ▷ A' ≫
          (α_ M H A').hom ≫ M ◁ (E ▷ A' ≫ G) ≫ (α_ M A' H).inv := by
        monoidal
    _ = H ◁ (λ_ A').inv ≫ (α_ H (𝟙_ C) A').inv ≫ ((ρ_ H).hom ≫ (λ_ H).inv) ▷ A' ≫ (α_ _ H A').hom ≫
          (η₂ ▷ (H ⊗ A') ≫ M ◁ G) ≫ (α_ M A' H).inv := by
        rw [hG]
        monoidal
    _ = H ◁ (λ_ A').inv ≫ (α_ H (𝟙_ C) A').inv ≫ ((ρ_ H).hom ≫ (λ_ H).inv) ▷ A' ≫ (α_ _ H A').hom ≫
          ((𝟙_ C) ◁ G ≫ η₂ ▷ (A' ⊗ H)) ≫ (α_ M A' H).inv := by
        rw [whisker_exchange]
    _ = G ≫ ((λ_ A').inv ≫ η₂ ▷ A') ▷ H := by
        monoidal

/-- **A cable passing two cups passes the nested cup** (Lemma 13.25): if the cable of `F` and `G` passes the outer
cup `η₁ : 𝟙 → A A'` and the cable `Wm` passes the inner cup `η₂ : 𝟙 → M`, both leaving `E` behind, and `G` absorbs
`E`, the cable of `F`, `Wm` and `G` passes the nested cup `η₁ ≫ A ◁ (η₂ ▷ A')`. -/
theorem cab_nested_cup {F : H ⊗ A ⟶ A ⊗ H} {Wm : H ⊗ M ⟶ M ⊗ H} {G : H ⊗ A' ⟶ A' ⊗ H} {η₁ : 𝟙_ C ⟶ A ⊗ A'}
    {η₂ : 𝟙_ C ⟶ M} (hG : E ▷ A' ≫ G = G)
    (h1 : H ◁ η₁ ≫ cab F G = (ρ_ H).hom ≫ (λ_ H).inv ≫ (η₁ ⊗ₘ E))
    (h2 : H ◁ η₂ ≫ Wm = (ρ_ H).hom ≫ (λ_ H).inv ≫ (η₂ ⊗ₘ E)) :
    H ◁ (η₁ ≫ A ◁ ((λ_ A').inv ≫ η₂ ▷ A')) ≫ cab F (cab Wm G) =
      (ρ_ H).hom ≫ (λ_ H).inv ≫ ((η₁ ≫ A ◁ ((λ_ A').inv ≫ η₂ ▷ A')) ⊗ₘ E) := by
  calc H ◁ (η₁ ≫ A ◁ ((λ_ A').inv ≫ η₂ ▷ A')) ≫ cab F (cab Wm G)
      = H ◁ η₁ ≫ (α_ H A A').inv ≫ ((H ⊗ A) ◁ ((λ_ A').inv ≫ η₂ ▷ A') ≫ F ▷ (M ⊗ A')) ≫ (α_ A H _).hom ≫
          A ◁ cab Wm G ≫ (α_ A _ H).inv := by
        unfold cab
        monoidal
    _ = H ◁ η₁ ≫ (α_ H A A').inv ≫ (F ▷ A' ≫ (A ⊗ H) ◁ ((λ_ A').inv ≫ η₂ ▷ A')) ≫ (α_ A H _).hom ≫
          A ◁ cab Wm G ≫ (α_ A _ H).inv := by
        rw [whisker_exchange]
    _ = H ◁ η₁ ≫ (α_ H A A').inv ≫ F ▷ A' ≫ (α_ A H A').hom ≫
          A ◁ (H ◁ ((λ_ A').inv ≫ η₂ ▷ A') ≫ cab Wm G) ≫ (α_ A _ H).inv := by
        monoidal
    _ = H ◁ η₁ ≫ (α_ H A A').inv ≫ F ▷ A' ≫ (α_ A H A').hom ≫
          A ◁ (G ≫ ((λ_ A').inv ≫ η₂ ▷ A') ▷ H) ≫ (α_ A _ H).inv := by
        rw [cab_cup_left hG h2]
    _ = (H ◁ η₁ ≫ cab F G) ≫ (A ◁ ((λ_ A').inv ≫ η₂ ▷ A')) ▷ H := by
        unfold cab
        monoidal
    _ = (ρ_ H).hom ≫ (λ_ H).inv ≫ ((η₁ ≫ A ◁ ((λ_ A').inv ≫ η₂ ▷ A')) ⊗ₘ E) := by
        rw [h1, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
        calc ((ρ_ H).hom ≫ (λ_ H).inv ≫ η₁ ▷ H ≫ (A ⊗ A') ◁ E) ≫ (A ◁ ((λ_ A').inv ≫ η₂ ▷ A')) ▷ H
            = (ρ_ H).hom ≫ (λ_ H).inv ≫ η₁ ▷ H ≫ ((A ⊗ A') ◁ E ≫ (A ◁ ((λ_ A').inv ≫ η₂ ▷ A')) ▷ H) := by
              simp only [Category.assoc]
          _ = (ρ_ H).hom ≫ (λ_ H).inv ≫ η₁ ▷ H ≫ ((A ◁ ((λ_ A').inv ≫ η₂ ▷ A')) ▷ H ≫ _ ◁ E) := by
              rw [whisker_exchange]
          _ = _ := by
              monoidal

end Nested

section Along

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (d : SymPlGH.MonoidalDagger C) {H A B K K' : C} {E : H ⟶ H}

/-- **A cable whose first passage is carried along a map** is the cable of the passage, the map entering beside the
rest of the word and its adjoint leaving. -/
theorem cab_passAlong_left (P : H ⊗ K ⟶ K ⊗ H) (φ : K' ⟶ K) (G : H ⊗ B ⟶ B ⊗ H) :
    cab (passAlong d P φ) G = H ◁ (φ ▷ B) ≫ cab P G ≫ (d.adjoint φ ▷ B) ▷ H := by
  calc cab (passAlong d P φ) G
      = H ◁ (φ ▷ B) ≫ (α_ H K B).inv ≫ P ▷ B ≫ (α_ K H B).hom ≫ (d.adjoint φ ▷ (H ⊗ B) ≫ K' ◁ G) ≫
          (α_ K' B H).inv := by
        unfold cab passAlong
        monoidal
    _ = H ◁ (φ ▷ B) ≫ (α_ H K B).inv ≫ P ▷ B ≫ (α_ K H B).hom ≫ (K ◁ G ≫ d.adjoint φ ▷ (B ⊗ H)) ≫
          (α_ K' B H).inv := by
        rw [whisker_exchange]
    _ = H ◁ (φ ▷ B) ≫ cab P G ≫ (d.adjoint φ ▷ B) ▷ H := by
        unfold cab
        monoidal

/-- **A cable whose second passage is carried along a map**, beside a first passage. -/
theorem cab_passAlong_right (F : H ⊗ A ⟶ A ⊗ H) (P : H ⊗ K ⟶ K ⊗ H) (φ : K' ⟶ K) (T : H ⊗ B ⟶ B ⊗ H) :
    cab F (cab (passAlong d P φ) T) =
      H ◁ (A ◁ (φ ▷ B)) ≫ cab F (cab P T) ≫ (A ◁ (d.adjoint φ ▷ B)) ▷ H := by
  rw [cab_passAlong_left]
  calc cab F (H ◁ (φ ▷ B) ≫ cab P T ≫ (d.adjoint φ ▷ B) ▷ H)
      = (α_ H A _).inv ≫ (F ▷ (K' ⊗ B) ≫ (A ⊗ H) ◁ (φ ▷ B)) ≫ (α_ A H _).hom ≫ A ◁ cab P T ≫
          (α_ A _ H).inv ≫ (A ◁ (d.adjoint φ ▷ B)) ▷ H := by
        unfold cab
        monoidal
    _ = (α_ H A _).inv ≫ ((H ⊗ A) ◁ (φ ▷ B) ≫ F ▷ (K ⊗ B)) ≫ (α_ A H _).hom ≫ A ◁ cab P T ≫
          (α_ A _ H).inv ≫ (A ◁ (d.adjoint φ ▷ B)) ▷ H := by
        rw [whisker_exchange]
    _ = H ◁ (A ◁ (φ ▷ B)) ≫ cab F (cab P T) ≫ (A ◁ (d.adjoint φ ▷ B)) ▷ H := by
        unfold cab
        monoidal

/-- **A cable of passages carried along isometries passes a cup carried along them** (Lemma 15.17): if the cable of
`P` and `P'` passes `N` and the cup `η` is carried by the isometries `φ`, `φ'` to `N`, the cable of the carried
passages passes `η`. -/
theorem cab_passAlong_cup {K₂ K₂' : C} {P : H ⊗ K ⟶ K ⊗ H} {P' : H ⊗ K₂ ⟶ K₂ ⊗ H} {φ : K' ⟶ K} {φ' : K₂' ⟶ K₂}
    {T : H ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ H} (hφ : φ ≫ d.adjoint φ = 𝟙 K') (hφ' : φ' ≫ d.adjoint φ' = 𝟙 K₂')
    {N : 𝟙_ C ⟶ K ⊗ (K₂ ⊗ 𝟙_ C)} {η : 𝟙_ C ⟶ K' ⊗ (K₂' ⊗ 𝟙_ C)}
    (hη : η ≫ φ ▷ (K₂' ⊗ 𝟙_ C) ≫ K ◁ (φ' ▷ 𝟙_ C) = N)
    (hN : H ◁ N ≫ cab P (cab P' T) = (ρ_ H).hom ≫ (λ_ H).inv ≫ (N ⊗ₘ E)) :
    H ◁ η ≫ cab (passAlong d P φ) (cab (passAlong d P' φ') T) = (ρ_ H).hom ≫ (λ_ H).inv ≫ (η ⊗ₘ E) := by
  have hinv : N ≫ K ◁ (d.adjoint φ' ▷ 𝟙_ C) ≫ d.adjoint φ ▷ (K₂' ⊗ 𝟙_ C) = η := by
    rw [← hη]
    calc (η ≫ φ ▷ (K₂' ⊗ 𝟙_ C) ≫ K ◁ (φ' ▷ 𝟙_ C)) ≫ K ◁ (d.adjoint φ' ▷ 𝟙_ C) ≫ d.adjoint φ ▷ (K₂' ⊗ 𝟙_ C)
        = η ≫ φ ▷ (K₂' ⊗ 𝟙_ C) ≫ K ◁ ((φ' ≫ d.adjoint φ') ▷ 𝟙_ C) ≫ d.adjoint φ ▷ (K₂' ⊗ 𝟙_ C) := by
          simp only [Category.assoc, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      _ = η ≫ (φ ≫ d.adjoint φ) ▷ (K₂' ⊗ 𝟙_ C) := by
          rw [hφ', MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
            MonoidalCategory.comp_whiskerRight]
      _ = η := by rw [hφ, MonoidalCategory.id_whiskerRight, Category.comp_id]
  rw [cab_passAlong_left, cab_passAlong_right]
  calc H ◁ η ≫ H ◁ (φ ▷ (K₂' ⊗ 𝟙_ C)) ≫ (H ◁ (K ◁ (φ' ▷ 𝟙_ C)) ≫ cab P (cab P' T) ≫
        (K ◁ (d.adjoint φ' ▷ 𝟙_ C)) ▷ H) ≫ (d.adjoint φ ▷ (K₂' ⊗ 𝟙_ C)) ▷ H
      = (H ◁ (η ≫ φ ▷ (K₂' ⊗ 𝟙_ C) ≫ K ◁ (φ' ▷ 𝟙_ C)) ≫ cab P (cab P' T)) ≫
          (K ◁ (d.adjoint φ' ▷ 𝟙_ C) ≫ d.adjoint φ ▷ (K₂' ⊗ 𝟙_ C)) ▷ H := by
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (ρ_ H).hom ≫ (λ_ H).inv ≫ (N ▷ H ≫ (K ⊗ (K₂ ⊗ 𝟙_ C)) ◁ E) ≫
          (K ◁ (d.adjoint φ' ▷ 𝟙_ C) ≫ d.adjoint φ ▷ (K₂' ⊗ 𝟙_ C)) ▷ H := by
        rw [hη, ← Category.assoc, hN, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
    _ = (ρ_ H).hom ≫ (λ_ H).inv ≫ (N ▷ H ≫ ((K ◁ (d.adjoint φ' ▷ 𝟙_ C) ≫ d.adjoint φ ▷ (K₂' ⊗ 𝟙_ C)) ▷ H ≫
          _ ◁ E)) := by
        have hx : (K ⊗ (K₂ ⊗ 𝟙_ C)) ◁ E ≫ (K ◁ (d.adjoint φ' ▷ 𝟙_ C) ≫ d.adjoint φ ▷ (K₂' ⊗ 𝟙_ C)) ▷ H =
            (K ◁ (d.adjoint φ' ▷ 𝟙_ C) ≫ d.adjoint φ ▷ (K₂' ⊗ 𝟙_ C)) ▷ H ≫ (K' ⊗ (K₂' ⊗ 𝟙_ C)) ◁ E :=
          whisker_exchange _ _
        simp only [Category.assoc]
        rw [hx]
    _ = (ρ_ H).hom ≫ (λ_ H).inv ≫ (η ⊗ₘ E) := by
        rw [MonoidalCategory.tensorHom_def, ← hinv]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]

end Along

end SymPlGH.Evaluation.Odd.Record
