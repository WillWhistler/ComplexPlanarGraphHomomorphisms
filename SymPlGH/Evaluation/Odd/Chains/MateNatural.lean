module

public import SymPlGH.Evaluation.Odd.Chains.ChainR

/-!
# The genuine mate of a passage is natural (Lemma 15.16)

Lemma 15.16 and its proof (`R` is natural for the product, coproduct, unit and counit of `P`, with unitary
genuine mates, since `b` and `χ` are, with a separate verification for genuine mates).

For a wire `W` with dual `Wᵛ`, cup and cap satisfying both snake identities, and a passage
`r : Y ⊗ W ⟶ W ⊗ Y`, the genuine mate `wireMate cup cap r : Y ⊗ Wᵛ ⟶ Wᵛ ⊗ Y` (ChainR.lean):

* `wireMate_natural`: is natural in the passing object whenever `r^*` is;
* `wireMate_unique`: is the only map passing the cup together with `r` (`r` unitary);
* `cupPass_passA2`: the composite of two cup-passing pairs passes the cup;
* `wireMate_passMul`, `wireMate_passUnit`: if `r` is unitary and natural for the product and the unit
  of a Frobenius algebra `A` passing `W`, so is its mate.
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

variable {W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (cap : W ⊗ Wd ⟶ 𝟙_ C)

/-- The cup-passing identity of a pair of passages through `Wᵛ` and `W`. -/
def CupPass {Y : C} (rd : Y ⊗ Wd ⟶ Wd ⊗ Y) (r : Y ⊗ W ⟶ W ⊗ Y) : Prop :=
  (ρ_ Y).inv ≫ (Y ◁ cup) ≫ (α_ Y Wd W).inv ≫ (rd ▷ W) ≫ (α_ Wd Y W).hom ≫ (Wd ◁ r) ≫
    (α_ Wd W Y).inv = (λ_ Y).inv ≫ (cup ▷ Y)

/-- **The mate is natural in the passing object.** -/
theorem wireMate_natural {Y Y' : C} (f : Y ⟶ Y') (r : Y ⊗ W ⟶ W ⊗ Y) (r' : Y' ⊗ W ⟶ W ⊗ Y')
    (h : (W ◁ f) ≫ d.adjoint r' = d.adjoint r ≫ (f ▷ W)) :
    (f ▷ Wd) ≫ wireMate (d := d) cup cap r' = wireMate (d := d) cup cap r ≫ (Wd ◁ f) := by
  unfold wireMate
  calc (f ▷ Wd) ≫ (λ_ (Y' ⊗ Wd)).inv ≫ (cup ▷ (Y' ⊗ Wd)) ≫ (α_ Wd W (Y' ⊗ Wd)).hom ≫
        (Wd ◁ (α_ W Y' Wd).inv) ≫ (Wd ◁ (d.adjoint r' ▷ Wd)) ≫ (Wd ◁ (α_ Y' W Wd).hom) ≫
        (Wd ◁ (Y' ◁ cap)) ≫ (Wd ◁ (ρ_ Y').hom)
      = (λ_ (Y ⊗ Wd)).inv ≫ (cup ▷ (Y ⊗ Wd)) ≫ ((Wd ⊗ W) ◁ (f ▷ Wd)) ≫
          (α_ Wd W (Y' ⊗ Wd)).hom ≫
          (Wd ◁ (α_ W Y' Wd).inv) ≫ (Wd ◁ (d.adjoint r' ▷ Wd)) ≫ (Wd ◁ (α_ Y' W Wd).hom) ≫
          (Wd ◁ (Y' ◁ cap)) ≫ (Wd ◁ (ρ_ Y').hom) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc]
    _ = (λ_ (Y ⊗ Wd)).inv ≫ (cup ▷ (Y ⊗ Wd)) ≫ (α_ Wd W (Y ⊗ Wd)).hom ≫
          (Wd ◁ (α_ W Y Wd).inv) ≫ (Wd ◁ (((W ◁ f) ≫ d.adjoint r') ▷ Wd)) ≫
          (Wd ◁ (α_ Y' W Wd).hom) ≫ (Wd ◁ (Y' ◁ cap)) ≫ (Wd ◁ (ρ_ Y').hom) := by monoidal
    _ = (λ_ (Y ⊗ Wd)).inv ≫ (cup ▷ (Y ⊗ Wd)) ≫ (α_ Wd W (Y ⊗ Wd)).hom ≫
          (Wd ◁ (α_ W Y Wd).inv) ≫ (Wd ◁ (d.adjoint r ▷ Wd)) ≫ (Wd ◁ (α_ Y W Wd).hom) ≫
          (Wd ◁ ((f ▷ (W ⊗ Wd)) ≫ (Y' ◁ cap))) ≫ (Wd ◁ (ρ_ Y').hom) := by rw [h]; monoidal
    _ = _ := by
        rw [← MonoidalCategory.whisker_exchange]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp (f := f ▷ 𝟙_ C),
          MonoidalCategory.rightUnitor_naturality, MonoidalCategory.whiskerLeft_comp]

/-- **The mate is the only map passing the cup with a unitary passage.** -/
theorem wireMate_unique
    (snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)
    {Y : C} (r : Y ⊗ W ⟶ W ⊗ Y) (hr : r ≫ d.adjoint r = 𝟙 _) (rd : Y ⊗ Wd ⟶ Wd ⊗ Y)
    (hc : CupPass cup rd r) : rd = wireMate (d := d) cup cap r := by
  unfold CupPass at hc
  have hc' : (ρ_ Y).inv ≫ (Y ◁ cup) ≫ (α_ Y Wd W).inv ≫ (rd ▷ W) =
      (λ_ Y).inv ≫ (cup ▷ Y) ≫ (α_ Wd W Y).hom ≫ (Wd ◁ d.adjoint r) ≫ (α_ Wd Y W).inv := by
    have := congrArg (· ≫ (α_ Wd W Y).hom ≫ (Wd ◁ d.adjoint r) ≫ (α_ Wd Y W).inv) hc
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hr,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id] at this
    exact this
  calc rd = (Y ◁ ((λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom)) ≫
        rd := by rw [snake_Wd, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = (Y ◁ (λ_ Wd).inv) ≫ (Y ◁ (cup ▷ Wd)) ≫ (Y ◁ (α_ Wd W Wd).hom) ≫
          (α_ Y Wd (W ⊗ Wd)).inv ≫ ((Y ⊗ Wd) ◁ cap) ≫ (rd ▷ 𝟙_ C) ≫ (ρ_ (Wd ⊗ Y)).hom := by
        rw [MonoidalCategory.rightUnitor_naturality]; monoidal
    _ = (Y ◁ (λ_ Wd).inv) ≫ (Y ◁ (cup ▷ Wd)) ≫ (Y ◁ (α_ Wd W Wd).hom) ≫
          (α_ Y Wd (W ⊗ Wd)).inv ≫ (rd ▷ (W ⊗ Wd)) ≫ ((Wd ⊗ Y) ◁ cap) ≫
          (ρ_ (Wd ⊗ Y)).hom := by rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (ρ_ Y).inv ▷ Wd ≫ (((Y ◁ cup) ≫ (α_ Y Wd W).inv ≫ (rd ▷ W)) ▷ Wd) ≫
          (α_ (Wd ⊗ Y) W Wd).hom ≫ ((Wd ⊗ Y) ◁ cap) ≫ (ρ_ (Wd ⊗ Y)).hom := by monoidal
    _ = ((((ρ_ Y).inv ≫ (Y ◁ cup) ≫ (α_ Y Wd W).inv ≫ (rd ▷ W))) ▷ Wd) ≫
          (α_ (Wd ⊗ Y) W Wd).hom ≫ ((Wd ⊗ Y) ◁ cap) ≫ (ρ_ (Wd ⊗ Y)).hom := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = _ := by rw [hc']; unfold wireMate; monoidal

section Frobenius

variable {A : FrobeniusAlgebra d}

/-- The double passage through `A ⊗ A` is unitary when the passage is. -/
theorem passA2_unitary {Z : C} {β : A.obj ⊗ Z ⟶ Z ⊗ A.obj}
    (h : β ≫ d.adjoint β = 𝟙 _ ∧ d.adjoint β ≫ β = 𝟙 _) :
    passA2 β ≫ d.adjoint (passA2 β) = 𝟙 _ ∧ d.adjoint (passA2 β) ≫ passA2 β = 𝟙 _ := by
  have a1 : (A.obj ◁ β) ≫ (A.obj ◁ d.adjoint β) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, h.1, MonoidalCategory.whiskerLeft_id]
  have a2 : (β ▷ A.obj) ≫ (d.adjoint β ▷ A.obj) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, h.1, MonoidalCategory.id_whiskerRight]
  have b1 : (A.obj ◁ d.adjoint β) ≫ (A.obj ◁ β) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, h.2, MonoidalCategory.whiskerLeft_id]
  have b2 : (d.adjoint β ▷ A.obj) ≫ (β ▷ A.obj) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, h.2, MonoidalCategory.id_whiskerRight]
  unfold passA2
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, Category.assoc]
  constructor
  · simp only [Iso.hom_inv_id_assoc, reassoc_of% a2, Iso.inv_hom_id_assoc, reassoc_of% a1,
      Iso.hom_inv_id]
  · simp only [Iso.inv_hom_id_assoc, reassoc_of% b1, Iso.hom_inv_id_assoc, reassoc_of% b2,
      Iso.inv_hom_id]

/-- **Cup passing is compatible with the composite passage of `A ⊗ A`.** -/
theorem cupPass_passA2 {rd : A.obj ⊗ Wd ⟶ Wd ⊗ A.obj} {r : A.obj ⊗ W ⟶ W ⊗ A.obj}
    (hc : CupPass cup rd r) : CupPass cup (passA2 rd) (passA2 r) := by
  unfold CupPass at *
  calc (ρ_ (A.obj ⊗ A.obj)).inv ≫ ((A.obj ⊗ A.obj) ◁ cup) ≫ (α_ (A.obj ⊗ A.obj) Wd W).inv ≫
        (passA2 rd ▷ W) ≫ (α_ Wd (A.obj ⊗ A.obj) W).hom ≫ (Wd ◁ passA2 r) ≫
        (α_ Wd W (A.obj ⊗ A.obj)).inv
      = ((ρ_ (A.obj ⊗ A.obj)).inv ≫ ((A.obj ⊗ A.obj) ◁ cup) ≫ (α_ A.obj A.obj (Wd ⊗ W)).hom ≫
          (A.obj ◁ (α_ A.obj Wd W).inv) ≫ (A.obj ◁ (rd ▷ W)) ≫ (A.obj ◁ (α_ Wd A.obj W).hom) ≫
          (α_ A.obj Wd (A.obj ⊗ W)).inv) ≫ (rd ▷ (A.obj ⊗ W)) ≫ ((Wd ⊗ A.obj) ◁ r) ≫
          ((α_ Wd A.obj (W ⊗ A.obj)).hom ≫ (Wd ◁ (α_ A.obj W A.obj).inv) ≫ (Wd ◁ (r ▷ A.obj)) ≫
          (Wd ◁ (α_ W A.obj A.obj).hom) ≫ (α_ Wd W (A.obj ⊗ A.obj)).inv) := by
        unfold passA2; monoidal
    _ = ((ρ_ (A.obj ⊗ A.obj)).inv ≫ ((A.obj ⊗ A.obj) ◁ cup) ≫ (α_ A.obj A.obj (Wd ⊗ W)).hom ≫
          (A.obj ◁ (α_ A.obj Wd W).inv) ≫ (A.obj ◁ (rd ▷ W)) ≫ (A.obj ◁ (α_ Wd A.obj W).hom) ≫
          (α_ A.obj Wd (A.obj ⊗ W)).inv) ≫ ((A.obj ⊗ Wd) ◁ r) ≫ (rd ▷ (W ⊗ A.obj)) ≫
          ((α_ Wd A.obj (W ⊗ A.obj)).hom ≫ (Wd ◁ (α_ A.obj W A.obj).inv) ≫ (Wd ◁ (r ▷ A.obj)) ≫
          (Wd ◁ (α_ W A.obj A.obj).hom) ≫ (α_ Wd W (A.obj ⊗ A.obj)).inv) := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = (A.obj ◁ ((ρ_ A.obj).inv ≫ (A.obj ◁ cup) ≫ (α_ A.obj Wd W).inv ≫ (rd ▷ W) ≫ (α_ Wd A.obj W).hom ≫ (Wd ◁ r) ≫ (α_ Wd W A.obj).inv)) ≫ (α_ A.obj (Wd ⊗ W) A.obj).inv ≫
          (((α_ A.obj Wd W).inv ≫ (rd ▷ W) ≫ (α_ Wd A.obj W).hom ≫ (Wd ◁ r) ≫
            (α_ Wd W A.obj).inv) ▷ A.obj) ≫ (α_ (Wd ⊗ W) A.obj A.obj).hom := by
        monoidal
    _ = (((ρ_ A.obj).inv ≫ (A.obj ◁ cup) ≫ (α_ A.obj Wd W).inv ≫ (rd ▷ W) ≫ (α_ Wd A.obj W).hom ≫ (Wd ◁ r) ≫ (α_ Wd W A.obj).inv) ▷ A.obj) ≫ (α_ (Wd ⊗ W) A.obj A.obj).hom := by
        (conv_lhs => rw [hc])
        monoidal
    _ = _ := by rw [hc]; monoidal

/-- **The mate of a unitary passage natural for the product is natural for the product.** -/
theorem wireMate_passMul
    (snake_W : (ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = 𝟙 W)
    (snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)
    {r : A.obj ⊗ W ⟶ W ⊗ A.obj} (hu : r ≫ d.adjoint r = 𝟙 _ ∧ d.adjoint r ≫ r = 𝟙 _)
    (hm : PassMul r) : PassMul (wireMate (d := d) cup cap r) := by
  rw [passMul_iff] at *
  have hT := passA2_unitary (A := A) hu
  have h' : (W ◁ A.mul) ≫ d.adjoint r = d.adjoint (passA2 r) ≫ (A.mul ▷ W) := by
    calc (W ◁ A.mul) ≫ d.adjoint r
        = (d.adjoint (passA2 r) ≫ passA2 r) ≫ (W ◁ A.mul) ≫ d.adjoint r := by
          rw [hT.2, Category.id_comp]
      _ = d.adjoint (passA2 r) ≫ ((A.mul ▷ W) ≫ r) ≫ d.adjoint r := by
          rw [hm]; simp only [Category.assoc]
      _ = _ := by rw [Category.assoc, hu.1, Category.comp_id]
  rw [wireMate_natural cup cap A.mul (passA2 r) r h']
  congr 1
  symm
  apply wireMate_unique cup cap snake_Wd (passA2 r) hT.1
  exact cupPass_passA2 cup (wireMate_cup cup cap snake_W r hu.2)

/-- **The mate of a unitary passage passing the unit passes the unit.** -/
theorem wireMate_passUnit
    (snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)
    {r : A.obj ⊗ W ⟶ W ⊗ A.obj} (hu : r ≫ d.adjoint r = 𝟙 _ ∧ d.adjoint r ≫ r = 𝟙 _)
    (hn : PassUnit r) : PassUnit (wireMate (d := d) cup cap r) := by
  unfold PassUnit at *
  have e : (A.unit ▷ W) ≫ r = ((λ_ W).hom ≫ (ρ_ W).inv) ≫ (W ◁ A.unit) := by
    rw [← Category.id_comp ((A.unit ▷ W) ≫ r), ← Iso.hom_inv_id (λ_ W), Category.assoc,
      Category.assoc, hn]
  have h' : (W ◁ A.unit) ≫ d.adjoint r =
      d.adjoint ((λ_ W).hom ≫ (ρ_ W).inv) ≫ (A.unit ▷ W) := by
    have r0 : d.adjoint ((λ_ W).hom ≫ (ρ_ W).inv) = (ρ_ W).hom ≫ (λ_ W).inv := by
      rw [d.adjoint_comp, d.adjoint_leftUnitor, ← d.adjoint_rightUnitor, d.adjoint_adjoint]
    rw [r0]
    calc (W ◁ A.unit) ≫ d.adjoint r
        = (ρ_ W).hom ≫ (λ_ W).inv ≫ (((λ_ W).hom ≫ (ρ_ W).inv) ≫ (W ◁ A.unit)) ≫
            d.adjoint r := by simp
      _ = _ := by rw [← e, Category.assoc, hu.1, Category.comp_id]; simp only [Category.assoc]
  have m0 : wireMate (d := d) cup cap ((λ_ W).hom ≫ (ρ_ W).inv) = (λ_ Wd).hom ≫ (ρ_ Wd).inv := by
    unfold wireMate
    have r0 : d.adjoint ((λ_ W).hom ≫ (ρ_ W).inv) = (ρ_ W).hom ≫ (λ_ W).inv := by
      rw [d.adjoint_comp, d.adjoint_leftUnitor, ← d.adjoint_rightUnitor, d.adjoint_adjoint]
    rw [r0]
    calc _ = (λ_ Wd).hom ≫ ((λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫
          (ρ_ Wd).hom) ≫ (ρ_ Wd).inv := by monoidal
      _ = _ := by rw [snake_Wd, Category.id_comp]
  calc (λ_ Wd).inv ≫ (A.unit ▷ Wd) ≫ wireMate (d := d) cup cap r
      = (λ_ Wd).inv ≫ wireMate (d := d) cup cap ((λ_ W).hom ≫ (ρ_ W).inv) ≫ (Wd ◁ A.unit) := by
        rw [wireMate_natural cup cap A.unit _ r h']
    _ = _ := by rw [m0]; simp

end Frobenius

end SymPlGH.Evaluation.Odd.Chains
