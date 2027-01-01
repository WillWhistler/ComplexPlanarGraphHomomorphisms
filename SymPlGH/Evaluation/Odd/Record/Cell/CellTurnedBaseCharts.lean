module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellActRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistCompare
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossedHostBase
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScale
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The charts of the blocks at the cell are multiplicative into the middle pair (Lemma 15.17)

Lemmas 15.16 and 15.17 (the opposite action and the right trace), Section 15.

On the words over the alphabet of the cell, with the product `μ` of the middle pair `W Wᵛ` given by the right cap:

* `RNatCell.cellHostPadChart_mul`: **the chart of the host letters carries the twisted product of the probes to `μ`**
  at the scale `c = √q / (√n √m)` of the pad algebra (`jHostChart_mul`, the inclusion of the pad, the right cap);
* `RNatCell.cellVac_probeMul`: the letters of the two vacua carry the host product with the native twist to the
  twisted product of the probes (the native twist is the compressed joint crossing, the vacua are closed);
* `RNatCell.cellChart_mul`: **the chart of each block is multiplicative**, `(F_b ⊗ F_b) μ = c (m_b ≫ F_b)` with the
  unscaled product `m_b` of the vacuum;
* `RNatCell.cellChart_twist_mul`, `RNatCell.cellChart_twistBack_mul`: **the native twist interchanges the charts of the
  two blocks**, and the passage of the strand `true` through the vacuum `false`, its adjoint, interchanges them back.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The product of the middle pair through the right cap**: the right action of the pair `W Wᵛ` on `Wᵛ ⊗ 𝟙`,
read between the unitors as the contraction of `Wᵛ` with the first letter, gives on `(W ⊗ 𝟙) (Wᵛ ⊗ 𝟙)` the product
of the pair with evaluation `ev`. -/
theorem midPair_mul_of_rightCap {W Wd : C} (ev : Wd ⊗ W ⟶ 𝟙_ C)
    (cRA : (Wd ⊗ 𝟙_ C) ⊗ ((W ⊗ 𝟙_ C) ⊗ (Wd ⊗ 𝟙_ C)) ⟶ Wd ⊗ 𝟙_ C)
    (hR : ((Wd ⊗ 𝟙_ C) ◁ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ≫ cRA =
      ((ρ_ Wd).hom ▷ (W ⊗ Wd)) ≫ dualRightAct ev ≫ (ρ_ Wd).inv) :
    (((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) ⊗ₘ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ≫ (α_ _ _ _).hom ≫ ((W ⊗ 𝟙_ C) ◁ cRA) =
      ((α_ W Wd (W ⊗ Wd)).hom ≫ (W ◁ (α_ Wd W Wd).inv) ≫ (W ◁ (ev ▷ Wd)) ≫ (W ◁ (λ_ Wd).hom)) ≫
        ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv) := by
  have h2 : ((ρ_ Wd).inv ⊗ₘ ((ρ_ W).inv ⊗ₘ (ρ_ Wd).inv)) ≫ cRA = dualRightAct ev ≫ (ρ_ Wd).inv := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, hR, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  rw [← Category.assoc, associator_naturality, Category.assoc, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, h2]
  unfold dualRightAct
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- **A split closed range carries the product**: for an isometry `ι` with range projection `P` and a product `m`
closed on the range, the restricted product followed by `ι` is the product of the two inclusions. -/
theorem split_mul_incl {X A : C} (ι : X ⟶ A) (j : A ⟶ X) (P : A ⟶ A) (m : A ⊗ A ⟶ A) (hι : ι ≫ j = 𝟙 X)
    (hP : j ≫ ι = P) (hm : (P ⊗ₘ P) ≫ m ≫ P = (P ⊗ₘ P) ≫ m) :
    ((ι ⊗ₘ ι) ≫ m ≫ j) ≫ ι = (ι ⊗ₘ ι) ≫ m := by
  have hιP : ι ≫ P = ι := by rw [← hP, ← Category.assoc, hι, Category.id_comp]
  have e : (ι ⊗ₘ ι) = (ι ⊗ₘ ι) ≫ (P ⊗ₘ P) := by rw [MonoidalCategory.tensorHom_comp_tensorHom, hιP]
  calc ((ι ⊗ₘ ι) ≫ m ≫ j) ≫ ι = (ι ⊗ₘ ι) ≫ m ≫ P := by rw [Category.assoc, Category.assoc, hP]
    _ = ((ι ⊗ₘ ι) ≫ (P ⊗ₘ P)) ≫ m ≫ P := by rw [← e]
    _ = ((ι ⊗ₘ ι) ≫ (P ⊗ₘ P)) ≫ m := by rw [Category.assoc, hm, ← Category.assoc]
    _ = (ι ⊗ₘ ι) ≫ m := by rw [← e]

/-- A unit `u` that is a left unit of `m` is idempotent for `m`. -/
theorem unit_sq_of_left {A : C} (u : 𝟙_ C ⟶ A) (m : A ⊗ A ⟶ A) (hl : (λ_ A).inv ≫ (u ▷ A) ≫ m = 𝟙 A) :
    (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ m = u := by
  calc (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ m = u ≫ ((λ_ A).inv ≫ (u ▷ A) ≫ m) := by
        rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc]
    _ = u := by rw [hl, Category.comp_id]

end Generic

section Linear

universe u' v'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C]

/-- **The left leg of a chart on a twisted product, with the unscaled unit of the second factor**: when the twist
passes the unit `u` of the second factor and `u u = u`, the twisted product of two copies of `x ↦ x ⊗ u` is the
product of the first factor followed by `x ↦ x ⊗ u`. -/
theorem twist_legL_mul {A B : C} (κ : B ⊗ A ⟶ A ⊗ B) (u : 𝟙_ C ⟶ B) (m : A ⊗ A ⟶ A) (n : B ⊗ B ⟶ B)
    (hu : (u ▷ A) ≫ κ = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ u)) (hn : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ n = u) :
    (((ρ_ A).inv ≫ (A ◁ u)) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ u))) ≫ Fine.twist A B κ ≫ (m ⊗ₘ n) =
      m ≫ (ρ_ A).inv ≫ (A ◁ u) := by
  have h : ((λ_ A).hom ≫ (ρ_ A).inv) ≫ (𝟙 A ⊗ₘ u) = (u ⊗ₘ 𝟙 A) ≫ κ := by
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, hu, Category.assoc]
  have tw := Fine.twist_map ((λ_ A).hom ≫ (ρ_ A).inv) κ (𝟙 A) u (𝟙 A) u h
  have e1 : (((ρ_ A).inv ≫ (A ◁ u)) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ u))) =
      ((ρ_ A).inv ⊗ₘ (ρ_ A).inv) ≫ ((𝟙 A ⊗ₘ u) ⊗ₘ (𝟙 A ⊗ₘ u)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom]
  have e2 : (((ρ_ A).inv ⊗ₘ (ρ_ A).inv) ≫ Fine.twist A (𝟙_ C) ((λ_ A).hom ≫ (ρ_ A).inv)) =
      (ρ_ (A ⊗ A)).inv ≫ ((A ⊗ A) ◁ (λ_ (𝟙_ C)).inv) := by
    unfold Fine.twist
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  have hn' : (u ⊗ₘ u) ≫ n = (λ_ (𝟙_ C)).hom ≫ u :=
    (cancel_epi (λ_ (𝟙_ C)).inv).1 (by rw [Iso.inv_hom_id_assoc]; exact hn)
  rw [e1, Category.assoc, ← reassoc_of% tw, reassoc_of% e2, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, hn', MonoidalCategory.tensorHom_def,
    MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- **The right leg of a chart on a twisted product, with the unscaled unit of the first factor**: when the twist
passes the unit `u` of the first factor and `u u = u`, the twisted product of two copies of `y ↦ u ⊗ y` is the
product of the second factor followed by `y ↦ u ⊗ y`. -/
theorem twist_legR_mul {A B : C} (κ : B ⊗ A ⟶ A ⊗ B) (u : 𝟙_ C ⟶ A) (m : A ⊗ A ⟶ A) (n : B ⊗ B ⟶ B)
    (hu : (B ◁ u) ≫ κ = (ρ_ B).hom ≫ (λ_ B).inv ≫ (u ▷ B)) (hm : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ m = u) :
    (((λ_ B).inv ≫ (u ▷ B)) ⊗ₘ ((λ_ B).inv ≫ (u ▷ B))) ≫ Fine.twist A B κ ≫ (m ⊗ₘ n) =
      n ≫ (λ_ B).inv ≫ (u ▷ B) := by
  have h : ((ρ_ B).hom ≫ (λ_ B).inv) ≫ (u ⊗ₘ 𝟙 B) = (𝟙 B ⊗ₘ u) ≫ κ := by
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, hu, Category.assoc]
  have tw := Fine.twist_map ((ρ_ B).hom ≫ (λ_ B).inv) κ u (𝟙 B) u (𝟙 B) h
  have e1 : (((λ_ B).inv ≫ (u ▷ B)) ⊗ₘ ((λ_ B).inv ≫ (u ▷ B))) =
      ((λ_ B).inv ⊗ₘ (λ_ B).inv) ≫ ((u ⊗ₘ 𝟙 B) ⊗ₘ (u ⊗ₘ 𝟙 B)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_id]
  have e2 : (((λ_ B).inv ⊗ₘ (λ_ B).inv) ≫ Fine.twist (𝟙_ C) B ((ρ_ B).hom ≫ (λ_ B).inv)) =
      (λ_ (B ⊗ B)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ (B ⊗ B)) := by
    unfold Fine.twist
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  have hm' : (u ⊗ₘ u) ≫ m = (λ_ (𝟙_ C)).hom ≫ u :=
    (cancel_epi (λ_ (𝟙_ C)).inv).1 (by rw [Iso.inv_hom_id_assoc]; exact hm)
  rw [e1, Category.assoc, ← reassoc_of% tw, reassoc_of% e2, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, hm', MonoidalCategory.tensorHom_def',
    MonoidalCategory.comp_whiskerRight]
  monoidal

/-- **The two legs of a chart on a twisted product in the order of the host multiply to the identity**: the leg
`x ↦ x ⊗ u_B` times the leg `y ↦ u_A ⊗ y`, through the twist passing `u_B`, with `u_A`, `u_B` unital. -/
theorem twist_legLR_mul {A B : C} (κ : B ⊗ A ⟶ A ⊗ B) (uA : 𝟙_ C ⟶ A) (uB : 𝟙_ C ⟶ B) (m : A ⊗ A ⟶ A)
    (n : B ⊗ B ⟶ B) (hu : (uB ▷ A) ≫ κ = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ uB))
    (hmR : (ρ_ A).inv ≫ (A ◁ uA) ≫ m = 𝟙 A) (hnL : (λ_ B).inv ≫ (uB ▷ B) ≫ n = 𝟙 B) :
    (((ρ_ A).inv ≫ (A ◁ uB)) ⊗ₘ ((λ_ B).inv ≫ (uA ▷ B))) ≫ Fine.twist A B κ ≫ (m ⊗ₘ n) = 𝟙 (A ⊗ B) := by
  have hk : 𝟙 (𝟙_ C ⊗ 𝟙_ C) ≫ (uA ⊗ₘ uB) = (uB ⊗ₘ uA) ≫ κ := by
    rw [Category.id_comp, MonoidalCategory.tensorHom_def' uB uA, Category.assoc, hu,
      MonoidalCategory.tensorHom_def uA uB]
    monoidal
  have tw := Fine.twist_map (𝟙 (𝟙_ C ⊗ 𝟙_ C)) κ (𝟙 A) uB uA (𝟙 B) hk
  have e1 : (((ρ_ A).inv ≫ (A ◁ uB)) ⊗ₘ ((λ_ B).inv ≫ (uA ▷ B))) =
      ((ρ_ A).inv ⊗ₘ (λ_ B).inv) ≫ ((𝟙 A ⊗ₘ uB) ⊗ₘ (uA ⊗ₘ 𝟙 B)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  have e2 : ((ρ_ A).inv ⊗ₘ (λ_ B).inv) ≫ Fine.twist A B (𝟙 (𝟙_ C ⊗ 𝟙_ C)) = ((ρ_ A).inv ⊗ₘ (λ_ B).inv) := by
    unfold Fine.twist
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  rw [e1, Category.assoc, ← reassoc_of% tw, reassoc_of% e2, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, hmR, hnL,
    MonoidalCategory.id_tensorHom_id]

/-- **The two legs of a chart on a twisted product in the reversed order multiply to the twist**: the leg
`y ↦ u_A ⊗ y` times the leg `x ↦ x ⊗ u_B` is the twist, with `u_A`, `u_B` unital. -/
theorem twist_legRL_mul {A B : C} (κ : B ⊗ A ⟶ A ⊗ B) (uA : 𝟙_ C ⟶ A) (uB : 𝟙_ C ⟶ B) (m : A ⊗ A ⟶ A)
    (n : B ⊗ B ⟶ B) (hmL : (λ_ A).inv ≫ (uA ▷ A) ≫ m = 𝟙 A) (hnR : (ρ_ B).inv ≫ (B ◁ uB) ≫ n = 𝟙 B) :
    (((λ_ B).inv ≫ (uA ▷ B)) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ uB))) ≫ Fine.twist A B κ ≫ (m ⊗ₘ n) = κ := by
  have hk : κ ≫ (𝟙 A ⊗ₘ 𝟙 B) = (𝟙 B ⊗ₘ 𝟙 A) ≫ κ := by
    rw [MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.comp_id, Category.id_comp]
  have tw := Fine.twist_map κ κ uA (𝟙 B) (𝟙 A) uB hk
  have e1 : (((λ_ B).inv ≫ (uA ▷ B)) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ uB))) =
      ((λ_ B).inv ⊗ₘ (ρ_ A).inv) ≫ ((uA ⊗ₘ 𝟙 B) ⊗ₘ (𝟙 A ⊗ₘ uB)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  have e2 : ((λ_ B).inv ⊗ₘ (ρ_ A).inv) ≫ Fine.twist (𝟙_ C) (𝟙_ C) κ = κ ≫ ((λ_ A).inv ⊗ₘ (ρ_ B).inv) := by
    unfold Fine.twist
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  rw [e1, Category.assoc, ← reassoc_of% tw, reassoc_of% e2, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, hmL, hnR,
    MonoidalCategory.id_tensorHom_id, Category.comp_id]

/-- The product of a pair with evaluation `ev` is `c` times the product with evaluation `c⁻¹ ev`. -/
theorem pairMul_smul_ev {W Wd : C} (ev : Wd ⊗ W ⟶ 𝟙_ C) {c : ℂ} (hc : c ≠ 0) :
    (α_ W Wd (W ⊗ Wd)).hom ≫ (W ◁ (α_ Wd W Wd).inv) ≫ (W ◁ (ev ▷ Wd)) ≫ (W ◁ (λ_ Wd).hom) =
      c • ((α_ W Wd (W ⊗ Wd)).hom ≫ (W ◁ (α_ Wd W Wd).inv) ≫ (W ◁ ((c⁻¹ • ev) ▷ Wd)) ≫ (W ◁ (λ_ Wd).hom)) := by
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **A chart into a pad included in a pair carries a product to the scaled product of the pair**: from the
multiplicativity of the chart `J` into the pad, of the inclusion `p` of the pad, and of the comparison `U` (scale
`c`). -/
theorem chart_pad_mul {H S W Z : C} (J : H ⟶ S) (p : S ⟶ W) (U : W ⟶ Z) (μH : H ⊗ H ⟶ H) (μS : S ⊗ S ⟶ S)
    (μW : W ⊗ W ⟶ W) (mZ : Z ⊗ Z ⟶ Z) (c : ℂ) (h1 : (U ⊗ₘ U) ≫ mZ = (c • μW) ≫ U)
    (h3 : (p ⊗ₘ p) ≫ μW = μS ≫ p) (h4 : (J ⊗ₘ J) ≫ μS = μH ≫ J) :
    ((J ≫ p ≫ U) ⊗ₘ (J ≫ p ≫ U)) ≫ mZ = c • (μH ≫ J ≫ p ≫ U) := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, h1, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, reassoc_of% h3, reassoc_of% h4]

namespace EndAlgebra

variable {d : MonoidalDagger C} (A : EndAlgebra d)

/-- The product of `E = M ⊗ Mᵛ` is `M` beside the right action of `E` on `Mᵛ`. -/
theorem mul_eq_whiskerLeft_rightAct : A.mul = (α_ A.M A.Md (A.M ⊗ A.Md)).hom ≫ (A.M ◁ A.rightAct) := by
  unfold mul rightAct
  simp only [MonoidalCategory.whiskerLeft_comp]

end EndAlgebra


/-- A passage of `k u` for a unit `u` and `k ≠ 0`, in the form of a twist passing the unit, gives the passage of
`u`. -/
theorem unitPassL_of_smul {A B : C} (τ : B ⊗ A ⟶ A ⊗ B) (u : 𝟙_ C ⟶ B) {k : ℂ} (hk : k ≠ 0)
    (h : (λ_ A).inv ≫ ((k • u) ▷ A) ≫ τ = (ρ_ A).inv ≫ (A ◁ (k • u))) :
    (u ▷ A) ≫ τ = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ u) := by
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul] at h
  rw [← smul_right_injective _ hk h, Iso.hom_inv_id_assoc]

/-- A passage of `k u` for a unit `u` and `k ≠ 0` on the right gives the passage of `u`. -/
theorem unitPassR_of_smul {A B : C} (τ : B ⊗ A ⟶ A ⊗ B) (u : 𝟙_ C ⟶ A) {k : ℂ} (hk : k ≠ 0)
    (h : (B ◁ (k • u)) ≫ τ = ((ρ_ B).hom ≫ (λ_ B).inv) ≫ ((k • u) ▷ B)) :
    (B ◁ u) ≫ τ = (ρ_ B).hom ≫ (λ_ B).inv ≫ (u ▷ B) := by
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul] at h
  rw [smul_right_injective _ hk h, Category.assoc]

/-- The left unit law of `k m` with the unit `k' u`, `k k' = 1`, is the left unit law of `m` with `u`. -/
theorem unitL_of_smul {A : C} (u : 𝟙_ C ⟶ A) (m : A ⊗ A ⟶ A) {k k' : ℂ} (hk : k * k' = 1)
    (h : (λ_ A).inv ≫ ((k' • u) ▷ A) ≫ (k • m) = 𝟙 A) : (λ_ A).inv ≫ (u ▷ A) ≫ m = 𝟙 A := by
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    smul_smul, mul_comm, hk, one_smul] at h
  exact h

/-- The right unit law of `k m` with the unit `k' u`, `k k' = 1`, is the right unit law of `m` with `u`. -/
theorem unitR_of_smul {A : C} (u : 𝟙_ C ⟶ A) (m : A ⊗ A ⟶ A) {k k' : ℂ} (hk : k * k' = 1)
    (h : (ρ_ A).inv ≫ (A ◁ (k' • u)) ≫ (k • m) = 𝟙 A) : (ρ_ A).inv ≫ (A ◁ u) ≫ m = 𝟙 A := by
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    smul_smul, mul_comm, hk, one_smul] at h
  exact h

section ChartLegs

variable {A B P Q Z : C} (ιA : A ⟶ P) (ιB : B ⟶ Q) (J₁ : P ⊗ Q ⟶ Z) {Z' : C} (J₂ : Z ⟶ Z') (μ : Z' ⊗ Z' ⟶ Z')
  (muPQ : (P ⊗ Q) ⊗ (P ⊗ Q) ⟶ P ⊗ Q) (κ : B ⊗ A ⟶ A ⊗ B) (mA : A ⊗ A ⟶ A) (mB : B ⊗ B ⟶ B) (uA : 𝟙_ C ⟶ A)
  (uB : 𝟙_ C ⟶ B) (c : ℂ)

include ιA ιB J₁ J₂ μ muPQ κ mA mB c in
/-- The chart of the two factors multiplies through the twisted product of the factors. -/
theorem chartPair_mul_of
    (hJ : ((J₁ ≫ J₂) ⊗ₘ (J₁ ≫ J₂)) ≫ μ = c • (muPQ ≫ J₁ ≫ J₂))
    (hV : ((ιA ⊗ₘ ιB) ⊗ₘ (ιA ⊗ₘ ιB)) ≫ muPQ = (Fine.twist A B κ ≫ (mA ⊗ₘ mB)) ≫ (ιA ⊗ₘ ιB)) :
    (((ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) ⊗ₘ ((ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂)) ≫ μ =
      c • ((Fine.twist A B κ ≫ (mA ⊗ₘ mB)) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hJ, Linear.comp_smul, ← Category.assoc, hV,
    Category.assoc]

/-- **The leg of a chart on the first factor is multiplicative** at the scale `c`. -/
theorem chartLegL_mul_of
    (hJ : ((J₁ ≫ J₂) ⊗ₘ (J₁ ≫ J₂)) ≫ μ = c • (muPQ ≫ J₁ ≫ J₂))
    (hV : ((ιA ⊗ₘ ιB) ⊗ₘ (ιA ⊗ₘ ιB)) ≫ muPQ = (Fine.twist A B κ ≫ (mA ⊗ₘ mB)) ≫ (ιA ⊗ₘ ιB))
    (huB : (uB ▷ A) ≫ κ = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ uB)) (hBl : (λ_ B).inv ≫ (uB ▷ B) ≫ mB = 𝟙 B) :
    (((ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂)) ≫ μ =
      c • (mA ≫ (ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by
  have hG := chartPair_mul_of ιA ιB J₁ J₂ μ muPQ κ mA mB c hJ hV
  have e : (ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂ =
      ((ρ_ A).inv ≫ (A ◁ uB)) ≫ ((ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by simp only [Category.assoc]
  rw [e, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hG, Linear.comp_smul, ← Category.assoc,
    ← Category.assoc, twist_legL_mul κ uB mA mB huB (unit_sq_of_left uB mB hBl)]
  simp only [Category.assoc]

/-- **The leg of a chart on the second factor is multiplicative** at the scale `c`. -/
theorem chartLegR_mul_of
    (hJ : ((J₁ ≫ J₂) ⊗ₘ (J₁ ≫ J₂)) ≫ μ = c • (muPQ ≫ J₁ ≫ J₂))
    (hV : ((ιA ⊗ₘ ιB) ⊗ₘ (ιA ⊗ₘ ιB)) ≫ muPQ = (Fine.twist A B κ ≫ (mA ⊗ₘ mB)) ≫ (ιA ⊗ₘ ιB))
    (huA : (B ◁ uA) ≫ κ = (ρ_ B).hom ≫ (λ_ B).inv ≫ (uA ▷ B)) (hAl : (λ_ A).inv ≫ (uA ▷ A) ≫ mA = 𝟙 A) :
    (((λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) ⊗ₘ ((λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂)) ≫ μ =
      c • (mB ≫ (λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by
  have hG := chartPair_mul_of ιA ιB J₁ J₂ μ muPQ κ mA mB c hJ hV
  have e : (λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂ =
      ((λ_ B).inv ≫ (uA ▷ B)) ≫ ((ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by simp only [Category.assoc]
  rw [e, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hG, Linear.comp_smul, ← Category.assoc,
    ← Category.assoc, twist_legR_mul κ uA mA mB huA (unit_sq_of_left uA mA hAl)]
  simp only [Category.assoc]

/-- **The legs of a chart in the order of the host multiply to the chart**, at the scale `c`. -/
theorem chartLegLR_mul_of
    (hJ : ((J₁ ≫ J₂) ⊗ₘ (J₁ ≫ J₂)) ≫ μ = c • (muPQ ≫ J₁ ≫ J₂))
    (hV : ((ιA ⊗ₘ ιB) ⊗ₘ (ιA ⊗ₘ ιB)) ≫ muPQ = (Fine.twist A B κ ≫ (mA ⊗ₘ mB)) ≫ (ιA ⊗ₘ ιB))
    (huB : (uB ▷ A) ≫ κ = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ uB)) (hAr : (ρ_ A).inv ≫ (A ◁ uA) ≫ mA = 𝟙 A)
    (hBl : (λ_ B).inv ≫ (uB ▷ B) ≫ mB = 𝟙 B) :
    (((ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) ⊗ₘ ((λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂)) ≫ μ =
      c • ((ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by
  have hG := chartPair_mul_of ιA ιB J₁ J₂ μ muPQ κ mA mB c hJ hV
  have e1 : (ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂ =
      ((ρ_ A).inv ≫ (A ◁ uB)) ≫ ((ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by simp only [Category.assoc]
  have e2 : (λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂ =
      ((λ_ B).inv ≫ (uA ▷ B)) ≫ ((ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by simp only [Category.assoc]
  rw [e1, e2, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hG, Linear.comp_smul, ← Category.assoc,
    ← Category.assoc, twist_legLR_mul κ uA uB mA mB huB hAr hBl, Category.id_comp]

/-- **The legs of a chart in the reversed order multiply to the twist followed by the chart**, at the scale `c`. -/
theorem chartLegRL_mul_of
    (hJ : ((J₁ ≫ J₂) ⊗ₘ (J₁ ≫ J₂)) ≫ μ = c • (muPQ ≫ J₁ ≫ J₂))
    (hV : ((ιA ⊗ₘ ιB) ⊗ₘ (ιA ⊗ₘ ιB)) ≫ muPQ = (Fine.twist A B κ ≫ (mA ⊗ₘ mB)) ≫ (ιA ⊗ₘ ιB))
    (hAl : (λ_ A).inv ≫ (uA ▷ A) ≫ mA = 𝟙 A) (hBr : (ρ_ B).inv ≫ (B ◁ uB) ≫ mB = 𝟙 B) :
    (((λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂)) ≫ μ =
      c • (κ ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by
  have hG := chartPair_mul_of ιA ιB J₁ J₂ μ muPQ κ mA mB c hJ hV
  have e1 : (ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂ =
      ((ρ_ A).inv ≫ (A ◁ uB)) ≫ ((ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by simp only [Category.assoc]
  have e2 : (λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂ =
      ((λ_ B).inv ≫ (uA ▷ B)) ≫ ((ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) := by simp only [Category.assoc]
  rw [e1, e2, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hG, Linear.comp_smul, ← Category.assoc,
    ← Category.assoc, twist_legRL_mul κ uA uB mA mB hAl hBr, Category.assoc]

end ChartLegs

section ChartLegsTwist

variable {A B P Q Z : C} (ιA : A ⟶ P) (ιB : B ⟶ Q) (J₁ : P ⊗ Q ⟶ Z) {Z' : C} (J₂ : Z ⟶ Z') (μ : Z' ⊗ Z' ⟶ Z')
  (muPQ : (P ⊗ Q) ⊗ (P ⊗ Q) ⟶ P ⊗ Q) (κ : B ⊗ A ⟶ A ⊗ B) (mA : A ⊗ A ⟶ A) (mB : B ⊗ B ⟶ B) (uA : 𝟙_ C ⟶ A)
  (uB : 𝟙_ C ⟶ B) (c : ℂ)

/-- **The twist interchanges the legs of a chart** (Lemma 15.16): `κ ≫ (F_A ⊗ F_B) ≫ μ = (F_B ⊗ F_A) ≫ μ`. -/
theorem chartLegs_twist_of
    (hJ : ((J₁ ≫ J₂) ⊗ₘ (J₁ ≫ J₂)) ≫ μ = c • (muPQ ≫ J₁ ≫ J₂))
    (hV : ((ιA ⊗ₘ ιB) ⊗ₘ (ιA ⊗ₘ ιB)) ≫ muPQ = (Fine.twist A B κ ≫ (mA ⊗ₘ mB)) ≫ (ιA ⊗ₘ ιB))
    (huB : (uB ▷ A) ≫ κ = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ uB)) (hAl : (λ_ A).inv ≫ (uA ▷ A) ≫ mA = 𝟙 A)
    (hAr : (ρ_ A).inv ≫ (A ◁ uA) ≫ mA = 𝟙 A) (hBl : (λ_ B).inv ≫ (uB ▷ B) ≫ mB = 𝟙 B)
    (hBr : (ρ_ B).inv ≫ (B ◁ uB) ≫ mB = 𝟙 B) :
    κ ≫ (((ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) ⊗ₘ ((λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂)) ≫ μ =
      (((λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂)) ≫ μ := by
  rw [chartLegLR_mul_of ιA ιB J₁ J₂ μ muPQ κ mA mB uA uB c hJ hV huB hAr hBl,
    chartLegRL_mul_of ιA ιB J₁ J₂ μ muPQ κ mA mB uA uB c hJ hV hAl hBr, Linear.comp_smul]

/-- **A left inverse of the twist interchanges the legs back** (Lemma 15.17): `κ' ≫ (F_B ⊗ F_A) ≫ μ = (F_A ⊗ F_B) ≫ μ`
when `κ' ≫ κ = 𝟙`. -/
theorem chartLegs_twistBack_of (κ' : A ⊗ B ⟶ B ⊗ A) (hκ : κ' ≫ κ = 𝟙 (A ⊗ B))
    (hJ : ((J₁ ≫ J₂) ⊗ₘ (J₁ ≫ J₂)) ≫ μ = c • (muPQ ≫ J₁ ≫ J₂))
    (hV : ((ιA ⊗ₘ ιB) ⊗ₘ (ιA ⊗ₘ ιB)) ≫ muPQ = (Fine.twist A B κ ≫ (mA ⊗ₘ mB)) ≫ (ιA ⊗ₘ ιB))
    (huB : (uB ▷ A) ≫ κ = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ uB)) (hAl : (λ_ A).inv ≫ (uA ▷ A) ≫ mA = 𝟙 A)
    (hAr : (ρ_ A).inv ≫ (A ◁ uA) ≫ mA = 𝟙 A) (hBl : (λ_ B).inv ≫ (uB ▷ B) ≫ mB = 𝟙 B)
    (hBr : (ρ_ B).inv ≫ (B ◁ uB) ≫ mB = 𝟙 B) :
    κ' ≫ (((λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) ⊗ₘ ((ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂)) ≫ μ =
      (((ρ_ A).inv ≫ (A ◁ uB) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂) ⊗ₘ ((λ_ B).inv ≫ (uA ▷ B) ≫ (ιA ⊗ₘ ιB) ≫ J₁ ≫ J₂)) ≫ μ := by
  rw [chartLegRL_mul_of ιA ιB J₁ J₂ μ muPQ κ mA mB uA uB c hJ hV hAl hBr,
    chartLegLR_mul_of ιA ιB J₁ J₂ μ muPQ κ mA mB uA uB c hJ hV huB hAr hBl, Linear.comp_smul, ← Category.assoc, hκ,
    Category.id_comp]

end ChartLegsTwist

/-- `chart_pad_mul` for a chart equal to the composite. -/
theorem chart_pad_mul' {H S W Z : C} (K : H ⟶ Z) (J : H ⟶ S) (p : S ⟶ W) (U : W ⟶ Z) (hK : K = J ≫ p ≫ U)
    (μH : H ⊗ H ⟶ H) (μS : S ⊗ S ⟶ S) (μW : W ⊗ W ⟶ W) (mZ : Z ⊗ Z ⟶ Z) (c : ℂ)
    (h1 : (U ⊗ₘ U) ≫ mZ = (c • μW) ≫ U) (h3 : (p ⊗ₘ p) ≫ μW = μS ≫ p) (h4 : (J ⊗ₘ J) ≫ μS = μH ≫ J) :
    (K ⊗ₘ K) ≫ mZ = c • (μH ≫ K) := by
  subst hK
  exact chart_pad_mul J p U μH μS μW mZ c h1 h3 h4

end Linear

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)


open scoped Notation.Rn Notation.RLaws Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.ExtCY_2
  Notation.cw Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2
  Notation.PassY Notation.CrossEY Notation.MuCY Notation.padIncl Notation.WCY Notation.BraidedY Notation.Ut_Uf
  Notation.κY Notation.mulY Notation.CTY Notation.StrandY_2 Notation.RN Notation.Rb_3 Notation.lawsb_3 Notation.dW_2
  Notation.BW_MW


/-! ### The product of the middle pair and the chart of the host letters on the pad -/

/-- **The product of the middle pair `W Wᵛ`** on the words over the alphabet of the cell: the right action of the pair
on the letter `Wᵛ` beside `W`. -/
abbrev cellMidMul : (wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗ (wireListWord Y [false] ⊗ wireListWord Y [true])
    ⟶ wireListWord Y [false] ⊗ wireListWord Y [true] :=
  (α_ (wireListWord Y [false]) (wireListWord Y [true]) (wireListWord Y [false] ⊗ wireListWord Y [true])).hom ≫
    (wireListWord Y [false] ◁ cellRightActD Y)

/-- The chart of the host letters on the pad, into the middle pair. -/
abbrev cellHostPadChart : (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
      FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) : Detectors.Alpha.AWords (LObjY)) ⟶
    wireListWord Y [false] ⊗ wireListWord Y [true] :=
  Y.jHostChartL ≫ cellPadUnitors Y

/-- **The scale of the chart of the host letters into the pad algebra**, `√(q/|R|)⁻¹ · √|L|`. -/
abbrev cellHostPadScale (pr : OddSupportPair (FramedCyclicPresentation.localPalette D period)) : ℂ :=
  hadamardClassScale (Fin (Fintype.card (Fin q) / pr.rightSupport.card)) * chartUnitScale (Fin q) pr.leftSupport

omit [NeZero period] in
/-- The host pad scale is nonzero. -/
theorem cellHostPadScale_ne : cellHostPadScale pair ≠ 0 := by
  have hR : 0 < pair.rightSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  have hL : 0 < pair.leftSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  have hRq : pair.rightSupport.card ≤ Fintype.card (Fin q) := Finset.card_le_univ _
  have hLq : pair.leftSupport.card ≤ Fintype.card (Fin q) := Finset.card_le_univ _
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨⟨0, Nat.div_pos hRq hR⟩⟩
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨⟨0, Nat.div_pos hLq hL⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, by simpa using lt_of_lt_of_le hR hRq⟩⟩
  refine mul_ne_zero (hadamardClassScale_ne_zero' _)
    (mul_ne_zero (mul_ne_zero (hadamardClassScale_ne_zero' _) (hadamardClassScale_ne_zero' _)) ?_)
  exact_mod_cast (Fintype.card_pos (α := Fin q)).ne'

omit [NeZero period] in
/-- **The scale of the pad algebra in terms of square roots**: `√q / (√n √m)`, `n = q/|R|`, `m = q/|L|`. -/
theorem cellHostPadScale_eq_sqrt : cellHostPadScale pair = ((Real.sqrt q : ℝ) : ℂ) *
    (((Real.sqrt (q / pair.rightSupport.card : ℕ) : ℝ) : ℂ) *
      ((Real.sqrt (q / pair.leftSupport.card : ℕ) : ℝ) : ℂ))⁻¹ := by
  have hR : 0 < pair.rightSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  have hRq : pair.rightSupport.card ≤ q := (Finset.card_le_univ _).trans (by simp)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_of_lt_of_le hR hRq)
  have hs : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  have hs0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  simp only [cellHostPadScale, chartUnitScale, hadamardClassScale, Fintype.card_fin]
  rw [show ((q : ℕ) : ℂ) = ((Real.sqrt q * Real.sqrt q : ℝ) : ℂ) by rw [hs]; push_cast; rfl]
  push_cast
  field_simp

omit [NeZero period] in
/-- The square of the scale of the pad algebra is `q / (n m)`. -/
theorem cellHostPadScale_sq : cellHostPadScale pair * cellHostPadScale pair =
    (q : ℂ) / ((turnedClassCount pair : ℕ) : ℂ) := by
  have hR : 0 < pair.rightSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  have hL : 0 < pair.leftSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  have hRq : pair.rightSupport.card ≤ q := (Finset.card_le_univ _).trans (by simp)
  have hLq : pair.leftSupport.card ≤ q := (Finset.card_le_univ _).trans (by simp)
  have hn : (0 : ℝ) < (q / pair.rightSupport.card : ℕ) := Nat.cast_pos.mpr (Nat.div_pos hRq hR)
  have hm : (0 : ℝ) < (q / pair.leftSupport.card : ℕ) := Nat.cast_pos.mpr (Nat.div_pos hLq hL)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_of_lt_of_le hR hRq)
  have sq : ∀ {x : ℝ}, 0 ≤ x → ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := fun hx => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  have n0 : ((Real.sqrt (q / pair.rightSupport.card : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
  have m0 : ((Real.sqrt (q / pair.leftSupport.card : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm).ne'
  rw [cellHostPadScale_eq_sqrt]
  calc _ = (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ)) /
        ((((Real.sqrt (q / pair.rightSupport.card : ℕ) : ℝ) : ℂ) *
          ((Real.sqrt (q / pair.rightSupport.card : ℕ) : ℝ) : ℂ)) *
        (((Real.sqrt (q / pair.leftSupport.card : ℕ) : ℝ) : ℂ) *
          ((Real.sqrt (q / pair.leftSupport.card : ℕ) : ℝ) : ℂ))) := by
        field_simp
    _ = _ := by
        rw [sq hq.le, sq hn.le, sq hm.le]
        simp only [turnedClassCount]
        push_cast
        rfl

/-- **The twisted product of the two probes** on the words over the alphabet of the cell, through the joint
crossing. -/
abbrev cellProbePairMul : ((FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
      FreeMonoidalCategory.of (Sum.inr (Sum.inl false))) ⊗ (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
      FreeMonoidalCategory.of (Sum.inr (Sum.inl false))) : Detectors.Alpha.AWords (LObjY)) ⟶
    FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) :=
  Fine.twist (Detectors.Alpha.wordChain (LiftsY) true).obj (Detectors.Alpha.wordChain (LiftsY) false).obj
      (InducedCategory.homMk (CrossEY) : (Detectors.Alpha.wordChain (LiftsY) false).obj ⊗
        (Detectors.Alpha.wordChain (LiftsY) true).obj ⟶ (Detectors.Alpha.wordChain (LiftsY) true).obj ⊗
          (Detectors.Alpha.wordChain (LiftsY) false).obj) ≫
    ((Detectors.Alpha.wordChain (LiftsY) true).mul ⊗ₘ (Detectors.Alpha.wordChain (LiftsY) false).mul)

/-- **The chart of the host letters is multiplicative into the middle pair, read in the bimodules** (Section 15): the
chart of the host letters on the pad, included into `W Wᵛ` between the unitors, carries the twisted product of the
probes to the product of the pair through the right cap, at the scale of the pad algebra. -/
theorem cellHostPadChart_mul_bim :
    ((cellHostPadChart Y).hom.hom ⊗ₘ (cellHostPadChart Y).hom.hom) ≫ (cellMidMul Y).hom.hom =
      cellHostPadScale pair • ((cellProbePairMul Y).hom.hom ≫ (cellHostPadChart Y).hom.hom) := by
  have g1 := midPair_mul_of_rightCap (C := BimCat _) (W := WCY) (WCY).dualEv (cellRightActD Y).hom.hom
    (cellRightActD_bim Y)
  have g2 := pairMul_smul_ev (C := BimCat _) (W := WCY) (WCY).dualEv (cellHostPadScale_ne (pair := pair))
  have g3 := BimCat.pairIncl_mul (BimCat.cutι (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WCY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)))
    (BimCat.cutι_iso (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WCY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))) (cellHostPadScale pair)
  have g4 := jHostChart_mul Y
  have h1 := g1.trans (congrArg (· ≫ ((ρ_ (WCY)).inv ⊗ₘ (ρ_ (BimCat.dualObj (WCY))).inv)) g2)
  have hK : (cellHostPadChart Y).hom.hom = Y.jHostChart ≫ (padIncl) ≫ (cellPadUnitors Y).hom.hom :=
    Category.assoc _ _ _
  have key := chart_pad_mul' (C := BimCat _) (cellHostPadChart Y).hom.hom Y.jHostChart (padIncl)
    (cellPadUnitors Y).hom.hom hK (cellProbePairMul Y).hom.hom _ _ (cellMidMul Y).hom.hom (cellHostPadScale pair) h1
      g3 g4
  exact key

/-- **The chart of the host letters is multiplicative into the middle pair** (Section 15): it carries the
twisted product of the two probes to the product of the pair `W Wᵛ`, at the scale of the pad algebra. -/
theorem cellHostPadChart_mul :
    (cellHostPadChart Y ⊗ₘ cellHostPadChart Y) ≫ cellMidMul Y = cellHostPadScale pair • (cellProbePairMul Y ≫
      cellHostPadChart Y) :=
  InducedCategory.hom_ext (InducedCategory.hom_ext (cellHostPadChart_mul_bim Y))

/-- **The joint crossing carries the vacua to the native twist** (Lemma 15.16): the native twist
followed by the two letters is the two letters followed by the joint crossing. -/
theorem cellNativeTwist_letters :
    (κY) ≫ (((VacY) true).ιW ⊗ₘ ((VacY) false).ιW) =
      (((VacY) false).ιW ⊗ₘ ((VacY) true).ιW) ≫ (InducedCategory.homMk (CrossEY) :
        (Detectors.Alpha.wordChain (LiftsY) false).obj ⊗ (Detectors.Alpha.wordChain (LiftsY) true).obj ⟶
          (Detectors.Alpha.wordChain (LiftsY) true).obj ⊗ (Detectors.Alpha.wordChain (LiftsY) false).obj) := by
  have k1 := cellNativeTwist_eq_cross Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have k2 := cellCross_keeps_vacua Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  apply InducedCategory.hom_ext
  exact (congrArg (· ≫ (((VacY) true).ι ⊗ₘ ((VacY) false).ι)) k1).trans k2.symm

/-- **The product of a vacuum followed by its letter is the product of the probe on the two letters** (Section 15):
the vacuum projection is closed under the product of the probe. -/
theorem cellVac_mulY_incl (b : Bool) :
    (mulY b) ≫ ((VacY) b).ιW = (((VacY) b).ιW ⊗ₘ ((VacY) b).ιW) ≫ (Detectors.Alpha.wordChain (LiftsY) b).mul :=
  split_mul_incl _ _ _ _ ((VacY) b).ιW_iso ((VacY) b).ιW_proj ((VacY) b).closure.rmul_eq

/-- **The letters of the two vacua carry the host product with the native twist to the twisted product of the
probes** (Lemma 15.16). -/
theorem cellVac_probeMul :
    ((((VacY) true).ιW ⊗ₘ ((VacY) false).ιW) ⊗ₘ (((VacY) true).ιW ⊗ₘ ((VacY) false).ιW)) ≫ cellProbePairMul Y =
      (Fine.twist (Ut) (Uf) (κY) ≫ ((mulY true) ⊗ₘ (mulY false))) ≫ (((VacY) true).ιW ⊗ₘ ((VacY) false).ιW) :=
  (Fine.twist_mul_map _ _ _ _ _ _ _ _ (cellVac_mulY_incl Y true) (cellVac_mulY_incl Y false)
    (cellNativeTwist_letters Y)).symm

/-- The scale `k'` of the unit of a vacuum is nonzero. -/
theorem cellVac_k'_ne (b : Bool) : RangeClosure.k' ((VacY) b).s ≠ 0 :=
  right_ne_zero_of_mul_eq_one (RangeClosure.k_mul_k' ((VacY) b).closure)

/-- **The native twist passes the unscaled unit of the vacuum `false`** (Lemma 15.16). -/
theorem cellUnitWord_false_pass :
    (cellUnitWord Y false ▷ (Ut)) ≫ (κY) = (λ_ (Ut)).hom ≫ (ρ_ (Ut)).inv ≫ ((Ut) ◁ cellUnitWord Y false) := by
  have h : (λ_ (Ut)).inv ≫ ((RangeClosure.k' ((VacY) false).s • cellUnitWord Y false) ▷ (Ut)) ≫ (κY) =
      (ρ_ (Ut)).inv ≫ ((Ut) ◁ (RangeClosure.k' ((VacY) false).s • cellUnitWord Y false)) := (BraidedY).twist.unitL
  exact unitPassL_of_smul (κY) (cellUnitWord Y false) (cellVac_k'_ne Y false) h

/-- **The native twist passes the unscaled unit of the vacuum `true`** (Lemma 15.16). -/
theorem cellUnitWord_true_pass :
    ((Uf) ◁ cellUnitWord Y true) ≫ (κY) = (ρ_ (Uf)).hom ≫ (λ_ (Uf)).inv ≫ (cellUnitWord Y true ▷ (Uf)) := by
  have h : ((Uf) ◁ (RangeClosure.k' ((VacY) true).s • cellUnitWord Y true)) ≫ (κY) =
      ((ρ_ (Uf)).hom ≫ (λ_ (Uf)).inv) ≫ ((RangeClosure.k' ((VacY) true).s • cellUnitWord Y true) ▷ (Uf)) :=
    (BraidedY).twist.unitR
  exact unitPassR_of_smul (κY) (cellUnitWord Y true) (cellVac_k'_ne Y true) h

/-- The unscaled unit of a vacuum is a left unit of its unscaled product. -/
theorem cellUnitWord_mulY_left (b : Bool) :
    (λ_ (blockWord Y b)).inv ≫ (cellUnitWord Y b ▷ blockWord Y b) ≫ (mulY b) = 𝟙 (blockWord Y b) := by
  have h : (λ_ (blockWord Y b)).inv ≫ ((RangeClosure.k' ((VacY) b).s • cellUnitWord Y b) ▷ blockWord Y b) ≫
      (RangeClosure.k ((VacY) b).s • (mulY b)) = 𝟙 (blockWord Y b) := ((VacY) b).alg.unit_mul
  exact unitL_of_smul (cellUnitWord Y b) (mulY b) (RangeClosure.k_mul_k' ((VacY) b).closure) h

/-- The unscaled unit of a vacuum is a right unit of its unscaled product. -/
theorem cellUnitWord_mulY_right (b : Bool) :
    (ρ_ (blockWord Y b)).inv ≫ (blockWord Y b ◁ cellUnitWord Y b) ≫ (mulY b) = 𝟙 (blockWord Y b) := by
  have h : (ρ_ (blockWord Y b)).inv ≫ (blockWord Y b ◁ (RangeClosure.k' ((VacY) b).s • cellUnitWord Y b)) ≫
      (RangeClosure.k ((VacY) b).s • (mulY b)) = 𝟙 (blockWord Y b) := ((VacY) b).alg.mul_unit
  exact unitR_of_smul (cellUnitWord Y b) (mulY b) (RangeClosure.k_mul_k' ((VacY) b).closure) h

/-- **The chart of each block is multiplicative into the middle pair** (Lemma 15.17): the
product of the pair on two charts of the block `b` is the scale of the pad algebra times the unscaled product of the
vacuum `b` followed by its chart. -/
theorem cellChart_mul (b : Bool) :
    (cellChart Y b ⊗ₘ cellChart Y b) ≫ cellMidMul Y = cellHostPadScale pair • ((mulY b) ≫ cellChart Y b) := by
  cases b
  · have a := chartLegR_mul_of ((VacY) true).ιW ((VacY) false).ιW Y.jHostChartL (cellPadUnitors Y) (cellMidMul Y)
      (cellProbePairMul Y) (κY) (mulY true) (mulY false) (cellUnitWord Y true) (cellHostPadScale pair)
        (cellHostPadChart_mul Y)
      (cellVac_probeMul Y) (cellUnitWord_true_pass Y) (cellUnitWord_mulY_left Y true)
    exact a
  · have a := chartLegL_mul_of ((VacY) true).ιW ((VacY) false).ιW Y.jHostChartL (cellPadUnitors Y) (cellMidMul Y)
      (cellProbePairMul Y) (κY) (mulY true) (mulY false) (cellUnitWord Y false) (cellHostPadScale pair)
        (cellHostPadChart_mul Y)
      (cellVac_probeMul Y) (cellUnitWord_false_pass Y) (cellUnitWord_mulY_left Y false)
    exact a

/-- **The native twist interchanges the charts of the two blocks** (Lemmas 15.16 and 15.17): `κ ≫ (F_t ⊗ F_f) ≫ μ =
(F_f ⊗ F_t) ≫ μ` on the words over the alphabet of the cell. -/
theorem cellChart_twist_mul :
    (κY) ≫ (cellChart Y true ⊗ₘ cellChart Y false) ≫ cellMidMul Y =
      (cellChart Y false ⊗ₘ cellChart Y true) ≫ cellMidMul Y := by
  have a := chartLegs_twist_of ((VacY) true).ιW ((VacY) false).ιW Y.jHostChartL (cellPadUnitors Y) (cellMidMul Y)
    (cellProbePairMul Y) (κY) (mulY true) (mulY false) (cellUnitWord Y true) (cellUnitWord Y false) (cellHostPadScale
      pair)
    (cellHostPadChart_mul Y) (cellVac_probeMul Y) (cellUnitWord_false_pass Y) (cellUnitWord_mulY_left Y true)
    (cellUnitWord_mulY_right Y true) (cellUnitWord_mulY_left Y false) (cellUnitWord_mulY_right Y false)
  exact a

/-- **The passage of the strand `true` through the vacuum `false` is the adjoint of the native twist** (Section 15),
the two strands being symmetric. -/
theorem cellStrand_true_false_adjoint :
    (StrandY true).pass (blockWord Y false) = (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (κY) :=
  (BraidedY).toStrandPassages.pass_true_eq
    (cellLastStrandsSymm Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)

/-- **The crossing back interchanges the charts back** (Lemma 15.17, the opposite action and the right trace): the
passage of the strand `true` through the vacuum `false` followed by `(F_f ⊗ F_t) ≫ μ` is `(F_t ⊗ F_f) ≫ μ`, the native
twist being unitary. -/
theorem cellChart_twistBack_mul :
    (StrandY true).pass (blockWord Y false) ≫ (cellChart Y false ⊗ₘ cellChart Y true) ≫ cellMidMul Y =
      (cellChart Y true ⊗ₘ cellChart Y false) ≫ cellMidMul Y := by
  have hκ : (StrandY true).pass (blockWord Y false) ≫ (κY) = 𝟙 _ :=
    (congrArg (· ≫ (κY)) (cellStrand_true_false_adjoint Y)).trans (BraidedY).twist.unitary
  have a := chartLegs_twistBack_of ((VacY) true).ιW ((VacY) false).ιW Y.jHostChartL (cellPadUnitors Y) (cellMidMul Y)
    (cellProbePairMul Y) (κY) (mulY true) (mulY false) (cellUnitWord Y true) (cellUnitWord Y false) (cellHostPadScale
      pair)
    _ hκ (cellHostPadChart_mul Y) (cellVac_probeMul Y) (cellUnitWord_false_pass Y) (cellUnitWord_mulY_left Y true)
    (cellUnitWord_mulY_right Y true) (cellUnitWord_mulY_left Y false) (cellUnitWord_mulY_right Y false)
  exact a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
