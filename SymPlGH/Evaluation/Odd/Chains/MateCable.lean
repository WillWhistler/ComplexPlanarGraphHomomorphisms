module

public import SymPlGH.Evaluation.Odd.Chains.ChainMate

/-!
# The mate of a cable (Lemma 15.16)

See Lemma 15.16 (the mate of the Morita factor through `Mᵛ`) and Lemma 15.16 (the right presentation through the
mate, for a word in the probe).

* `passCable`, `mateCable`: the cables of two passages through `M` and of two passages of an object to
  the right (`mateCable_unitary`);
* `EndAlgebra.EvPass s r`: the passages `s` through `Mᵛ` and `r` through `M` pass the evaluation together;
  `evMate_evPass` (the snake of `M`), `eq_evMate_of_evPass` (the snake of `Mᵛ`): the mate is the only map
  passing the evaluation with `r`; `evPass_cable`: cables of such pairs pass the evaluation;
* `evMate_passCable`: **the mate of a cable is the cable of the mates.**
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

section Cables

/-- **The cable of two passages through `M`**: `(Y₁ ⊗ Y₂) ⊗ M → M ⊗ (Y₁' ⊗ Y₂')`, through the second
letter, then the first. -/
def passCable {M Y₁ Y₂ Y₁' Y₂' : C} (r₁ : Y₁ ⊗ M ⟶ M ⊗ Y₁') (r₂ : Y₂ ⊗ M ⟶ M ⊗ Y₂') :
    (Y₁ ⊗ Y₂) ⊗ M ⟶ M ⊗ (Y₁' ⊗ Y₂') :=
  (α_ Y₁ Y₂ M).hom ≫ (Y₁ ◁ r₂) ≫ (α_ Y₁ M Y₂').inv ≫ (r₁ ▷ Y₂') ≫ (α_ M Y₁' Y₂').hom

/-- **The cable of two passages of `H` to the right**: `H ⊗ (Y₁ ⊗ Y₂) → (Y₁' ⊗ Y₂') ⊗ H`, through the
first letter, then the second. -/
def mateCable {H Y₁ Y₂ Y₁' Y₂' : C} (s₁ : H ⊗ Y₁ ⟶ Y₁' ⊗ H) (s₂ : H ⊗ Y₂ ⟶ Y₂' ⊗ H) :
    H ⊗ (Y₁ ⊗ Y₂) ⟶ (Y₁' ⊗ Y₂') ⊗ H :=
  (α_ H Y₁ Y₂).inv ≫ (s₁ ▷ Y₂) ≫ (α_ Y₁' H Y₂).hom ≫ (Y₁' ◁ s₂) ≫ (α_ Y₁' Y₂' H).inv

/-- The adjoint of the cable of two mates, written through associators and the adjoints of the
    mates. -/
theorem adjoint_mateCable {H Y₁ Y₂ Y₁' Y₂' : C} (s₁ : H ⊗ Y₁ ⟶ Y₁' ⊗ H) (s₂ : H ⊗ Y₂ ⟶ Y₂' ⊗ H) :
    d.adjoint (mateCable s₁ s₂) = (α_ Y₁' Y₂' H).hom ≫ (Y₁' ◁ d.adjoint s₂) ≫ (α_ Y₁' H Y₂).inv ≫
      (d.adjoint s₁ ▷ Y₂) ≫ (α_ H Y₁ Y₂).hom := by
  simp only [mateCable, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_associator,
    adjoint_associator_inv, Category.assoc]

/-- The cable of two unitary mates is unitary. -/
theorem mateCable_unitary {H Y₁ Y₂ Y₁' Y₂' : C} {s₁ : H ⊗ Y₁ ⟶ Y₁' ⊗ H} {s₂ : H ⊗ Y₂ ⟶ Y₂' ⊗ H}
    (h₁ : s₁ ≫ d.adjoint s₁ = 𝟙 _ ∧ d.adjoint s₁ ≫ s₁ = 𝟙 _)
    (h₂ : s₂ ≫ d.adjoint s₂ = 𝟙 _ ∧ d.adjoint s₂ ≫ s₂ = 𝟙 _) :
    mateCable s₁ s₂ ≫ d.adjoint (mateCable s₁ s₂) = 𝟙 _ ∧
      d.adjoint (mateCable s₁ s₂) ≫ mateCable s₁ s₂ = 𝟙 _ := by
  rw [adjoint_mateCable]
  constructor
  · simp only [mateCable, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₂.1, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h₁.1, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id]
  · simp only [mateCable, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h₁.2, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h₂.2, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id]

end Cables

namespace EndAlgebra

variable (A : EndAlgebra d)

/-- **A passage `r` through `M` and a passage `s` through `Mᵛ` pass the evaluation together**:
`ev (1 ⊗ r) = ev (s ⊗ 1)` as maps `(Mᵛ ⊗ Y) ⊗ M → Y'`. -/
def EvPass {Y Y' : C} (s : A.Md ⊗ Y ⟶ Y' ⊗ A.Md) (r : Y ⊗ A.M ⟶ A.M ⊗ Y') : Prop :=
  (α_ A.Md Y A.M).hom ≫ (A.Md ◁ r) ≫ (α_ A.Md A.M Y').inv ≫ (A.ev ▷ Y') ≫ (λ_ Y').hom =
    (s ▷ A.M) ≫ (α_ Y' A.Md A.M).hom ≫ (Y' ◁ A.ev) ≫ (ρ_ Y').hom

variable {A}

/-- **The mate of a passage passes the evaluation with it** (the snake of `M`). -/
theorem evMate_evPass (hs : A.Snake) {Y Y' : C} (r : Y ⊗ A.M ⟶ A.M ⊗ Y') : A.EvPass (evMate r) r := by
  unfold EvPass
  unfold EndAlgebra.Snake at hs
  calc (α_ A.Md Y A.M).hom ≫ (A.Md ◁ r) ≫ (α_ A.Md A.M Y').inv ≫ (A.ev ▷ Y') ≫ (λ_ Y').hom
      = ((A.Md ⊗ Y) ◁ ((λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫
          (ρ_ A.M).hom)) ≫ (α_ A.Md Y A.M).hom ≫ (A.Md ◁ r) ≫ (α_ A.Md A.M Y').inv ≫ (A.ev ▷ Y') ≫
          (λ_ Y').hom := by rw [hs, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = ((A.Md ⊗ Y) ◁ (λ_ A.M).inv) ≫ ((A.Md ⊗ Y) ◁ (A.unit ▷ A.M)) ≫
          ((A.Md ⊗ Y) ◁ (α_ A.M A.Md A.M).hom) ≫ (α_ (A.Md ⊗ Y) A.M (A.Md ⊗ A.M)).inv ≫
          (((A.Md ⊗ Y) ⊗ A.M) ◁ A.ev) ≫
          (((α_ A.Md Y A.M).hom ≫ (A.Md ◁ r) ≫ (α_ A.Md A.M Y').inv ≫ (A.ev ▷ Y') ≫ (λ_ Y').hom) ▷
            𝟙_ C) ≫ (ρ_ Y').hom := by monoidal
    _ = ((A.Md ⊗ Y) ◁ (λ_ A.M).inv) ≫ ((A.Md ⊗ Y) ◁ (A.unit ▷ A.M)) ≫
          ((A.Md ⊗ Y) ◁ (α_ A.M A.Md A.M).hom) ≫ (α_ (A.Md ⊗ Y) A.M (A.Md ⊗ A.M)).inv ≫
          (((α_ A.Md Y A.M).hom ≫ (A.Md ◁ r) ≫ (α_ A.Md A.M Y').inv ≫ (A.ev ▷ Y') ≫ (λ_ Y').hom) ▷
            (A.Md ⊗ A.M)) ≫ (Y' ◁ A.ev) ≫ (ρ_ Y').hom := by
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (evMate r ▷ A.M) ≫ (α_ Y' A.Md A.M).hom ≫ (Y' ◁ A.ev) ≫ (ρ_ Y').hom := by
        unfold evMate; monoidal

/-- **A map passing the evaluation with a passage is its mate** (the snake of `Mᵛ`). -/
theorem eq_evMate_of_evPass (hsd : A.SnakeDual) {Y Y' : C} {s : A.Md ⊗ Y ⟶ Y' ⊗ A.Md}
    {r : Y ⊗ A.M ⟶ A.M ⊗ Y'} (h : A.EvPass s r) : s = evMate r := by
  unfold EvPass at h
  unfold EndAlgebra.SnakeDual at hsd
  calc s = s ≫ (Y' ◁ ((ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫
        (λ_ A.Md).hom)) := by rw [hsd, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = (ρ_ (A.Md ⊗ Y)).inv ≫ (s ▷ 𝟙_ C) ≫ ((Y' ⊗ A.Md) ◁ A.unit) ≫
          (α_ (Y' ⊗ A.Md) A.M A.Md).inv ≫
          (((α_ Y' A.Md A.M).hom ≫ (Y' ◁ A.ev) ≫ (ρ_ Y').hom) ▷ A.Md) := by monoidal
    _ = (ρ_ (A.Md ⊗ Y)).inv ≫ ((A.Md ⊗ Y) ◁ A.unit) ≫ (s ▷ (A.M ⊗ A.Md)) ≫
          (α_ (Y' ⊗ A.Md) A.M A.Md).inv ≫
          (((α_ Y' A.Md A.M).hom ≫ (Y' ◁ A.ev) ≫ (ρ_ Y').hom) ▷ A.Md) := by
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (ρ_ (A.Md ⊗ Y)).inv ≫ ((A.Md ⊗ Y) ◁ A.unit) ≫ (α_ (A.Md ⊗ Y) A.M A.Md).inv ≫
          (((s ▷ A.M) ≫ (α_ Y' A.Md A.M).hom ≫ (Y' ◁ A.ev) ≫ (ρ_ Y').hom) ▷ A.Md) := by monoidal
    _ = (ρ_ (A.Md ⊗ Y)).inv ≫ ((A.Md ⊗ Y) ◁ A.unit) ≫ (α_ (A.Md ⊗ Y) A.M A.Md).inv ≫
          (((α_ A.Md Y A.M).hom ≫ (A.Md ◁ r) ≫ (α_ A.Md A.M Y').inv ≫ (A.ev ▷ Y') ≫ (λ_ Y').hom) ▷
            A.Md) := by rw [h]
    _ = evMate r := by unfold evMate; monoidal

/-- **Cables of pairs passing the evaluation pass the evaluation.** -/
theorem evPass_cable {Y₁ Y₂ Y₁' Y₂' : C} {s₁ : A.Md ⊗ Y₁ ⟶ Y₁' ⊗ A.Md} {s₂ : A.Md ⊗ Y₂ ⟶ Y₂' ⊗ A.Md}
    {r₁ : Y₁ ⊗ A.M ⟶ A.M ⊗ Y₁'} {r₂ : Y₂ ⊗ A.M ⟶ A.M ⊗ Y₂'} (h₁ : A.EvPass s₁ r₁) (h₂ : A.EvPass s₂ r₂) :
    A.EvPass (mateCable s₁ s₂) (passCable r₁ r₂) := by
  unfold EvPass at h₁ h₂ ⊢
  calc (α_ A.Md (Y₁ ⊗ Y₂) A.M).hom ≫ (A.Md ◁ passCable r₁ r₂) ≫ (α_ A.Md A.M (Y₁' ⊗ Y₂')).inv ≫
        (A.ev ▷ (Y₁' ⊗ Y₂')) ≫ (λ_ (Y₁' ⊗ Y₂')).hom
      = (α_ A.Md (Y₁ ⊗ Y₂) A.M).hom ≫ (A.Md ◁ (α_ Y₁ Y₂ A.M).hom) ≫ (α_ A.Md Y₁ (Y₂ ⊗ A.M)).inv ≫
          ((A.Md ⊗ Y₁) ◁ r₂) ≫ (α_ (A.Md ⊗ Y₁) A.M Y₂').inv ≫
          (((α_ A.Md Y₁ A.M).hom ≫ (A.Md ◁ r₁) ≫ (α_ A.Md A.M Y₁').inv ≫ (A.ev ▷ Y₁') ≫ (λ_ Y₁').hom) ▷
            Y₂') := by unfold passCable; monoidal
    _ = (α_ A.Md (Y₁ ⊗ Y₂) A.M).hom ≫ (A.Md ◁ (α_ Y₁ Y₂ A.M).hom) ≫ (α_ A.Md Y₁ (Y₂ ⊗ A.M)).inv ≫
          ((A.Md ⊗ Y₁) ◁ r₂) ≫ (α_ (A.Md ⊗ Y₁) A.M Y₂').inv ≫
          (((s₁ ▷ A.M) ≫ (α_ Y₁' A.Md A.M).hom ≫ (Y₁' ◁ A.ev) ≫ (ρ_ Y₁').hom) ▷ Y₂') := by rw [h₁]
    _ = (α_ A.Md (Y₁ ⊗ Y₂) A.M).hom ≫ (A.Md ◁ (α_ Y₁ Y₂ A.M).hom) ≫ (α_ A.Md Y₁ (Y₂ ⊗ A.M)).inv ≫
          ((A.Md ⊗ Y₁) ◁ r₂) ≫ (s₁ ▷ (A.M ⊗ Y₂')) ≫ (α_ Y₁' A.Md (A.M ⊗ Y₂')).hom ≫
          (Y₁' ◁ (α_ A.Md A.M Y₂').inv) ≫ (Y₁' ◁ (A.ev ▷ Y₂')) ≫ (Y₁' ◁ (λ_ Y₂').hom) := by monoidal
    _ = (α_ A.Md (Y₁ ⊗ Y₂) A.M).hom ≫ (A.Md ◁ (α_ Y₁ Y₂ A.M).hom) ≫ (α_ A.Md Y₁ (Y₂ ⊗ A.M)).inv ≫
          (s₁ ▷ (Y₂ ⊗ A.M)) ≫ ((Y₁' ⊗ A.Md) ◁ r₂) ≫ (α_ Y₁' A.Md (A.M ⊗ Y₂')).hom ≫
          (Y₁' ◁ (α_ A.Md A.M Y₂').inv) ≫ (Y₁' ◁ (A.ev ▷ Y₂')) ≫ (Y₁' ◁ (λ_ Y₂').hom) := by
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (α_ A.Md (Y₁ ⊗ Y₂) A.M).hom ≫ (A.Md ◁ (α_ Y₁ Y₂ A.M).hom) ≫ (α_ A.Md Y₁ (Y₂ ⊗ A.M)).inv ≫
          (s₁ ▷ (Y₂ ⊗ A.M)) ≫ (α_ Y₁' A.Md (Y₂ ⊗ A.M)).hom ≫ (Y₁' ◁ (α_ A.Md Y₂ A.M).inv) ≫
          (Y₁' ◁ ((α_ A.Md Y₂ A.M).hom ≫ (A.Md ◁ r₂) ≫ (α_ A.Md A.M Y₂').inv ≫ (A.ev ▷ Y₂') ≫
            (λ_ Y₂').hom)) := by monoidal
    _ = (α_ A.Md (Y₁ ⊗ Y₂) A.M).hom ≫ (A.Md ◁ (α_ Y₁ Y₂ A.M).hom) ≫ (α_ A.Md Y₁ (Y₂ ⊗ A.M)).inv ≫
          (s₁ ▷ (Y₂ ⊗ A.M)) ≫ (α_ Y₁' A.Md (Y₂ ⊗ A.M)).hom ≫ (Y₁' ◁ (α_ A.Md Y₂ A.M).inv) ≫
          (Y₁' ◁ ((s₂ ▷ A.M) ≫ (α_ Y₂' A.Md A.M).hom ≫ (Y₂' ◁ A.ev) ≫ (ρ_ Y₂').hom)) := by rw [h₂]
    _ = (mateCable s₁ s₂ ▷ A.M) ≫ (α_ (Y₁' ⊗ Y₂') A.Md A.M).hom ≫ ((Y₁' ⊗ Y₂') ◁ A.ev) ≫
          (ρ_ (Y₁' ⊗ Y₂')).hom := by unfold mateCable; monoidal

/-- **The mate of a cable is the cable of the mates** (the snakes of `M` and `Mᵛ`). -/
theorem evMate_passCable (hs : A.Snake) (hsd : A.SnakeDual) {Y₁ Y₂ Y₁' Y₂' : C}
    (r₁ : Y₁ ⊗ A.M ⟶ A.M ⊗ Y₁') (r₂ : Y₂ ⊗ A.M ⟶ A.M ⊗ Y₂') :
    evMate (passCable r₁ r₂) = mateCable (evMate r₁) (evMate r₂) :=
  (eq_evMate_of_evPass hsd (evPass_cable (evMate_evPass hs r₁) (evMate_evPass hs r₂))).symm

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
