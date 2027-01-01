module

public import SymPlGH.Evaluation.Odd.Fine.SHostHostKeep
public import SymPlGH.Evaluation.Odd.Fine.CutChart

/-!
# Cutting a right square to the corners of a unit projection (the proof of Lemma 15.16)

The proof of Lemma 15.16: `F(U c U^*)` satisfies the left and the right `A`-squares
with the twist `F(R_L)` on the corner, and they cut to the corners.

In a monoidal dagger category, let `p` be a self-adjoint idempotent endomorphism of the unit commuting
with `P` and `Y`, and `k : E → P`, `κ : Mp → Y` isometries with ranges the left actions of `p`.
Cutting a map `f` between tensor words in `P`, `Y` means `j f j'^*` for the tensor words `j`, `j'` in
`k`, `κ`.

* `cut_comp`: cuts compose when the middle range is the left action of `p`;
* `cut_rightSquare`: a right square `(1 ⊗ act) c = α⁻¹ (c ⊗ 1) α (1 ⊗ r) α⁻¹ (act ⊗ 1)` cuts to the right
  square of `c_p = (k ⊗ κ) c (κ^* ⊗ k^*)` with the action `r_S = (κ ⊗ k) act κ^*` and the twist
  `b_D = (k ⊗ k) r (k^* ⊗ k^*)`: the hypothesis `hsqS` of `b_restrict_of_keep`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains

universe u' v'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A unit endomorphism commuting with `A` and `B` commutes with `A ⊗ B`. -/
theorem unitCommutes_tensor {p : 𝟙_ C ⟶ 𝟙_ C} {A B : C} (hA : UnitCommutes p A) (hB : UnitCommutes p B) :
    UnitCommutes p (A ⊗ B) := by
  have hA' : unitLeft p A = unitRight p A := hA
  have hB' : unitLeft p B = unitRight p B := hB
  change unitLeft p (A ⊗ B) = unitRight p (A ⊗ B)
  rw [← unitLeft_whiskerRight, hA', ← whiskerLeft_unitLeft, hB', ← Chains.MoritaWire.unitRight_tensor]

/-- **Cuts compose** when the middle range is the left action of `p`. -/
theorem cut_comp (p : 𝟙_ C ⟶ 𝟙_ C) (hps : d.adjoint p = p) {A B D A' B' D' : C} (jA : A' ⟶ A)
    (jB : B' ⟶ B) (j_d : D' ⟶ D) (f : A ⟶ B) (g : B ⟶ D) (hB : d.adjoint jB ≫ jB = unitLeft p B)
    (hD : j_d ≫ unitLeft p D = j_d) :
    (jA ≫ f ≫ d.adjoint jB) ≫ (jB ≫ g ≫ d.adjoint j_d) = jA ≫ (f ≫ g) ≫ d.adjoint j_d := by
  have hD' : unitLeft p D ≫ d.adjoint j_d = d.adjoint j_d := by
    have := congrArg d.adjoint hD
    rwa [d.adjoint_comp, unitLeft_adjoint, hps] at this
  simp only [Category.assoc]
  rw [← Category.assoc (d.adjoint jB), hB, ← Category.assoc (unitLeft p B), unitLeft_natural,
    Category.assoc, hD']

/-- The range of a tensor of two cuts is the left action of `p`. -/
theorem tensor_range (p : 𝟙_ C ⟶ 𝟙_ C) (hp : p ≫ p = p) {A B A' B' : C} (hA : UnitCommutes p A)
    (j₁ : A' ⟶ A) (j₂ : B' ⟶ B) (h₁ : d.adjoint j₁ ≫ j₁ = unitLeft p A)
    (h₂ : d.adjoint j₂ ≫ j₂ = unitLeft p B) :
    d.adjoint (j₁ ⊗ₘ j₂) ≫ (j₁ ⊗ₘ j₂) = unitLeft p (A ⊗ B) := by
  have hA' : unitLeft p A = unitRight p A := hA
  rw [adjoint_tensorHom', MonoidalCategory.tensorHom_comp_tensorHom, h₁, h₂, MonoidalCategory.tensorHom_def,
    whiskerLeft_unitLeft, ← hA', ← MonoidalCategory.comp_whiskerRight, unitLeft_idem' hp,
    unitLeft_whiskerRight]

/-- A tensor of cuts lies in the range of the left action of `p` when its left factor does. -/
theorem tensor_supp (p : 𝟙_ C ⟶ 𝟙_ C) {A B A' B' : C} (j₁ : A' ⟶ A) (j₂ : B' ⟶ B)
    (h₁ : j₁ ≫ unitLeft p A = j₁) : (j₁ ⊗ₘ j₂) ≫ unitLeft p (A ⊗ B) = j₁ ⊗ₘ j₂ := by
  rw [← unitLeft_whiskerRight, MonoidalCategory.tensorHom_def', Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, h₁]

/-- **A right square cuts to the corners** (the proof of Lemma 15.16): the right square of `c` with the action
`act` and the twist `r` gives the right square of `c_p = (k ⊗ κ) c (κ^* ⊗ k^*)` with the action
`r_S = (κ ⊗ k) act κ^*` and the twist `b_D = (k ⊗ k) r (k^* ⊗ k^*)`. -/
theorem cut_rightSquare (p : 𝟙_ C ⟶ 𝟙_ C) (hp : p ≫ p = p) (hps : d.adjoint p = p) {E Mp P Y : C}
    (hpP : UnitCommutes p P) (hpY : UnitCommutes p Y) (k : E ⟶ P) (κ : Mp ⟶ Y)
    (hk : d.adjoint k ≫ k = unitLeft p P) (hκ : d.adjoint κ ≫ κ = unitLeft p Y)
    (hk1 : k ≫ d.adjoint k = 𝟙 E) (hκ1 : κ ≫ d.adjoint κ = 𝟙 Mp)
    (act : Y ⊗ P ⟶ Y) (c : P ⊗ Y ⟶ Y ⊗ P) (r : P ⊗ P ⟶ P ⊗ P)
    (hsq : (P ◁ act) ≫ c = (α_ P Y P).inv ≫ (c ▷ P) ≫ (α_ Y P P).hom ≫ (Y ◁ r) ≫ (α_ Y P P).inv ≫
      (act ▷ P)) :
    (E ◁ ((κ ⊗ₘ k) ≫ act ≫ d.adjoint κ)) ≫ ((k ⊗ₘ κ) ≫ c ≫ (d.adjoint κ ⊗ₘ d.adjoint k)) =
      (α_ E Mp E).inv ≫ (((k ⊗ₘ κ) ≫ c ≫ (d.adjoint κ ⊗ₘ d.adjoint k)) ▷ E) ≫ (α_ Mp E E).hom ≫
        (Mp ◁ ((k ⊗ₘ k) ≫ r ≫ (d.adjoint k ⊗ₘ d.adjoint k))) ≫ (α_ Mp E E).inv ≫
        (((κ ⊗ₘ k) ≫ act ≫ d.adjoint κ) ▷ E) := by
  have hk' : k ≫ unitLeft p P = k := by rw [← hk, ← Category.assoc, hk1, Category.id_comp]
  have hκ' : κ ≫ unitLeft p Y = κ := by rw [← hκ, ← Category.assoc, hκ1, Category.id_comp]
  -- ranges and supports of the tensor words
  have rEM := tensor_range (d := d) p hp hpP k κ hk hκ
  have rME := tensor_range (d := d) p hp hpY κ k hκ hk
  have rL := tensor_range (d := d) p hp (unitCommutes_tensor hpP hpY) (k ⊗ₘ κ) k rEM hk
  have rR := tensor_range (d := d) p hp (unitCommutes_tensor hpY hpP) (κ ⊗ₘ k) k rME hk
  have rM := tensor_range (d := d) p hp hpY κ (k ⊗ₘ k) hκ (tensor_range (d := d) p hp hpP k k hk hk)
  have sME := tensor_supp p κ k hκ'
  have sR := tensor_supp p (κ ⊗ₘ k) k sME
  have sM := tensor_supp p κ (k ⊗ₘ k) hκ'
  have sL := tensor_supp p (k ⊗ₘ κ) k (tensor_supp p k κ hk')
  -- the cut forms
  have e1 : E ◁ ((κ ⊗ₘ k) ≫ act ≫ d.adjoint κ) =
      (k ⊗ₘ (κ ⊗ₘ k)) ≫ (P ◁ act) ≫ d.adjoint (k ⊗ₘ κ) := by
    rw [adjoint_tensorHom', ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.id_comp, hk1]
  have e2 : (k ⊗ₘ κ) ≫ c ≫ (d.adjoint κ ⊗ₘ d.adjoint k) = (k ⊗ₘ κ) ≫ c ≫ d.adjoint (κ ⊗ₘ k) := by
    rw [adjoint_tensorHom']
  have e3 : (α_ E Mp E).inv = (k ⊗ₘ (κ ⊗ₘ k)) ≫ (α_ P Y P).inv ≫ d.adjoint ((k ⊗ₘ κ) ⊗ₘ k) := by
    rw [adjoint_tensorHom', adjoint_tensorHom', ← Category.assoc,
      MonoidalCategory.associator_inv_naturality, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, hk1, hκ1]
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]
  have e4 : ((k ⊗ₘ κ) ≫ c ≫ (d.adjoint κ ⊗ₘ d.adjoint k)) ▷ E =
      ((k ⊗ₘ κ) ⊗ₘ k) ≫ (c ▷ P) ≫ d.adjoint ((κ ⊗ₘ k) ⊗ₘ k) := by
    rw [adjoint_tensorHom', adjoint_tensorHom', ← MonoidalCategory.tensorHom_id,
      ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.id_comp, hk1]
  have e5 : (α_ Mp E E).hom = ((κ ⊗ₘ k) ⊗ₘ k) ≫ (α_ Y P P).hom ≫ d.adjoint (κ ⊗ₘ (k ⊗ₘ k)) := by
    rw [adjoint_tensorHom', adjoint_tensorHom', ← Category.assoc,
      MonoidalCategory.associator_naturality, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, hk1, hκ1]
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]
  have e6 : Mp ◁ ((k ⊗ₘ k) ≫ r ≫ (d.adjoint k ⊗ₘ d.adjoint k)) =
      (κ ⊗ₘ (k ⊗ₘ k)) ≫ (Y ◁ r) ≫ d.adjoint (κ ⊗ₘ (k ⊗ₘ k)) := by
    rw [adjoint_tensorHom', ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.id_comp, hκ1, adjoint_tensorHom']
  have e7 : (α_ Mp E E).inv = (κ ⊗ₘ (k ⊗ₘ k)) ≫ (α_ Y P P).inv ≫ d.adjoint ((κ ⊗ₘ k) ⊗ₘ k) := by
    rw [adjoint_tensorHom', adjoint_tensorHom', ← Category.assoc,
      MonoidalCategory.associator_inv_naturality, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, hk1, hκ1]
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]
  have e8 : ((κ ⊗ₘ k) ≫ act ≫ d.adjoint κ) ▷ E =
      ((κ ⊗ₘ k) ⊗ₘ k) ≫ (act ▷ P) ≫ d.adjoint (κ ⊗ₘ k) := by
    rw [adjoint_tensorHom', ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.id_comp, hk1]
  rw [e3, e4, e5, e6, e7, e8, e1, e2, cut_comp p hps _ (k ⊗ₘ κ) (κ ⊗ₘ k) _ _ rEM sME, hsq,
    cut_comp p hps _ ((κ ⊗ₘ k) ⊗ₘ k) (κ ⊗ₘ k) _ _ rR sME,
    cut_comp p hps _ (κ ⊗ₘ (k ⊗ₘ k)) (κ ⊗ₘ k) _ _ rM sME,
    cut_comp p hps _ (κ ⊗ₘ (k ⊗ₘ k)) (κ ⊗ₘ k) _ _ rM sME,
    cut_comp p hps _ ((κ ⊗ₘ k) ⊗ₘ k) (κ ⊗ₘ k) _ _ rR sME,
    cut_comp p hps _ ((k ⊗ₘ κ) ⊗ₘ k) (κ ⊗ₘ k) _ _ rL sME]

end SymPlGH.Evaluation.Odd.Fine
