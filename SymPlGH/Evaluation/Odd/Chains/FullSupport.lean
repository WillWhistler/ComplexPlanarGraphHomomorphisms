module

public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Full support of the wires between positions (Lemma 15.16 and Theorem 44.3)

See Theorem 44.3 and its proof, with Lemma 15.16 (for a nonzero central projection `a` of `K`,
`a Y z_(i,j) ≠ 0`, its dual `z_(i,j) Yᵛ a` being nonzero by the rank statement at the charge of `Yᵛ`; and
`z_c W z_d` has full support at both ends: `z_c W b != 0` for every block `b` of `K` under `z_d` by the rank
statement, and the left support `b' W z_d != 0` is the dual of `z_d Wᵛ b' != 0`).

* `ChainCore.FullSupport` (also read on `ChainData` through its core): for each of `W` and `Wᵛ`, every position `c`
  and every nonzero self-adjoint idempotent `e` of the unit, `z_c Y e ≠ 0`: the right support given by the rank
  statement of Lemma 15.16.
* `FullSupport.left_W`, `FullSupport.left_Wd`: the left supports `e Y z_c ≠ 0`, by the duality of `W` and `Wᵛ`
  as in Step 2. Bending through the cap carries `e W z_c` to `z_c Wᵛ e` (`cap_scalars`), bending through the cup
  carries `e Wᵛ z_c` to `z_c W e` (`cup_scalars`), and the snakes recover a map from its bend (`bend_cap`,
  `bend_cup`).

The chain facts of Lemma 15.16 alone do not give the support: `W = Wᵛ = K` with the unitors as cup and cap, the
seed `1`, trivial probes and passages, and two nonzero orthogonal central positions satisfy all of them, with
`z_c W z_d = 0` for `c ≠ d`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainCore

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  (D : ChainCore d act)

/-- **Full support of the wires between positions** (Lemma 15.16 and Theorem 44.3): for each of `W` and
`Wᵛ`, every position `c` and every nonzero self-adjoint idempotent `e` of the unit, `z_c Y e ≠ 0`. -/
structure FullSupport : Prop where
  W : ∀ (c : Fin D.hL × Fin D.hR) (e : 𝟙_ C ⟶ 𝟙_ C), e ≫ e = e → d.adjoint e = e → e ≠ 0 →
    lact (D.zL c.1 ≫ D.zR c.2) D.W ≫ ract e D.W ≠ 0
  Wd : ∀ (c : Fin D.hL × Fin D.hR) (e : 𝟙_ C ⟶ 𝟙_ C), e ≫ e = e → d.adjoint e = e → e ≠ 0 →
    lact (D.zL c.1 ≫ D.zR c.2) D.Wd ≫ ract e D.Wd ≠ 0

/-- An endomorphism of `Wᵛ` is recovered from its bend through the cap (the snake of `Wᵛ`). -/
theorem bend_cap (g : D.Wd ⟶ D.Wd) :
    (λ_ D.Wd).inv ≫ D.cup ▷ D.Wd ≫ (α_ D.Wd D.W D.Wd).hom ≫ D.Wd ◁ (D.W ◁ g ≫ D.cap) ≫ (ρ_ D.Wd).hom = g := by
  have e : g ≫ (λ_ D.Wd).inv ≫ D.cup ▷ D.Wd ≫ (α_ D.Wd D.W D.Wd).hom =
      (λ_ D.Wd).inv ≫ D.cup ▷ D.Wd ≫ (α_ D.Wd D.W D.Wd).hom ≫ D.Wd ◁ D.W ◁ g := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]
  calc (λ_ D.Wd).inv ≫ D.cup ▷ D.Wd ≫ (α_ D.Wd D.W D.Wd).hom ≫ D.Wd ◁ (D.W ◁ g ≫ D.cap) ≫ (ρ_ D.Wd).hom
      = (g ≫ (λ_ D.Wd).inv ≫ D.cup ▷ D.Wd ≫ (α_ D.Wd D.W D.Wd).hom) ≫ D.Wd ◁ D.cap ≫ (ρ_ D.Wd).hom := by
        rw [e, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = g := by
        simp only [Category.assoc]
        rw [D.snake_Wd, Category.comp_id]

/-- An endomorphism of `W` is recovered from its bend through the cup (the snake of `W`). -/
theorem bend_cup (g : D.W ⟶ D.W) :
    (ρ_ D.W).inv ≫ D.W ◁ (D.cup ≫ D.Wd ◁ g) ≫ (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W ≫ (λ_ D.W).hom = g := by
  have e : (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W ≫ (λ_ D.W).hom ≫ g =
      D.W ◁ D.Wd ◁ g ≫ (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W ≫ (λ_ D.W).hom := by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
  calc (ρ_ D.W).inv ≫ D.W ◁ (D.cup ≫ D.Wd ◁ g) ≫ (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W ≫ (λ_ D.W).hom
      = ((ρ_ D.W).inv ≫ D.W ◁ D.cup ≫ (α_ D.W D.Wd D.W).inv ≫ D.cap ▷ D.W ≫ (λ_ D.W).hom) ≫ g := by
        rw [MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [e]
    _ = g := by rw [D.snake_W, Category.id_comp]

/-- Bending through the cap carries `e W z` to `z Wᵛ e`. -/
theorem cap_scalars (e z : 𝟙_ C ⟶ 𝟙_ C) :
    (lact e D.W ≫ ract z D.W) ▷ D.Wd ≫ D.cap = D.W ◁ (lact z D.Wd ≫ ract e D.Wd) ≫ D.cap := by
  have l : (lact e D.W ≫ ract z D.W) ▷ D.Wd ≫ D.cap = D.W ◁ lact z D.Wd ≫ D.cap ≫ e := by
    rw [comp_whiskerRight, ← lact_tensor, ← whiskerLeft_lact, Category.assoc, lact_natural, lact_unit,
      Category.assoc]
  have r : D.W ◁ (lact z D.Wd ≫ ract e D.Wd) ≫ D.cap = D.W ◁ lact z D.Wd ≫ D.cap ≫ e := by
    rw [MonoidalCategory.whiskerLeft_comp, ← ract_tensor, Category.assoc, ract_natural, ract_unit]
  rw [l, r]

/-- Bending through the cup carries `e Wᵛ z` to `z W e`. -/
theorem cup_scalars (e z : 𝟙_ C ⟶ 𝟙_ C) :
    D.cup ≫ (lact e D.Wd ≫ ract z D.Wd) ▷ D.W = D.cup ≫ D.Wd ◁ (lact z D.W ≫ ract e D.W) := by
  have l : D.cup ≫ (lact e D.Wd ≫ ract z D.Wd) ▷ D.W = e ≫ D.cup ≫ D.Wd ◁ lact z D.W := by
    rw [comp_whiskerRight, ← lact_tensor, ← whiskerLeft_lact, ← Category.assoc, ← lact_natural, lact_unit,
      Category.assoc]
  have r : D.cup ≫ D.Wd ◁ (lact z D.W ≫ ract e D.W) = e ≫ D.cup ≫ D.Wd ◁ lact z D.W := by
    rw [MonoidalCategory.whiskerLeft_comp, ← ract_tensor, ← ract_natural, ← Category.assoc, ← ract_natural,
      ract_unit, Category.assoc]
  rw [l, r]

variable {D}

/-- **The left support of `W`** (Theorem 44.3): `e W z_c ≠ 0`, the dual of `z_c Wᵛ e ≠ 0`. -/
theorem FullSupport.left_W (h : D.FullSupport) (c : Fin D.hL × Fin D.hR) (e : 𝟙_ C ⟶ 𝟙_ C)
    (hi : e ≫ e = e) (hs : d.adjoint e = e) (hne : e ≠ 0) :
    lact e D.W ≫ ract (D.zL c.1 ≫ D.zR c.2) D.W ≠ 0 := by
  intro h0
  apply h.Wd c e hi hs hne
  rw [← bend_cap D (lact (D.zL c.1 ≫ D.zR c.2) D.Wd ≫ ract e D.Wd), ← cap_scalars, h0]
  simp

/-- **The left support of `Wᵛ`** (Theorem 44.3): `e Wᵛ z_c ≠ 0`, the dual of `z_c W e ≠ 0`. -/
theorem FullSupport.left_Wd (h : D.FullSupport) (c : Fin D.hL × Fin D.hR) (e : 𝟙_ C ⟶ 𝟙_ C)
    (hi : e ≫ e = e) (hs : d.adjoint e = e) (hne : e ≠ 0) :
    lact e D.Wd ≫ ract (D.zL c.1 ≫ D.zR c.2) D.Wd ≠ 0 := by
  intro h0
  apply h.W c e hi hs hne
  rw [← bend_cup D (lact (D.zL c.1 ≫ D.zR c.2) D.W ≫ ract e D.W), ← cup_scalars, h0]
  simp

end SymPlGH.Evaluation.Odd.Chains.ChainCore
