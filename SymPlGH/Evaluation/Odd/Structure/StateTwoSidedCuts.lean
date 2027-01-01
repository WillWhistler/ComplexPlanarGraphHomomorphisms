module

public import SymPlGH.Evaluation.Odd.Structure.StateCutLaws
public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre

/-!
# Two-sided cuts of a host by states and the passages of the host (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z`, and the `Z` controls are kept by the
crossings, by naturality for the actions of `B` and the code passage acting literally on copies; the block
units, orthogonal idempotents; the block units need not be central in the host:
`p_i x = x p_(σ_g⁻¹ i)` on the grade `g`).

For a host `H` with an associative product `μ` and orthogonal idempotent states `p_i`, without centrality in the host:

* `EndCuts.ofStates`: **the left and the right multiplications by the states are end cuts**, so the two-sided cut of a
  letter at `i` is `L_(p_i) R_(p_i)`;
* `passage_natural_stateRMul_left`, `passage_natural_stateRMul`: a passage natural for the product and passing a state
  literally is natural for the right multiplication by the state, on the passing and on the passed leg;
* `stateLetterCut_tensor_self`: **a self-passage of the host natural for the product on both legs and passing the
  states literally on both legs exchanges two two-sided cuts**;
* `pairCable_cut`: the passage of a pair through a letter by two such crossings carries the cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable {H : C} {μ : H ⊗ H ⟶ H}

/-- **The right multiplication followed by the product is the left multiplication inside**:
`(x p) y = x (p y)`. -/
theorem whiskerRight_stateRMul_mul_eq (assoc : (μ ▷ H) ≫ μ = (α_ H H H).hom ≫ (H ◁ μ) ≫ μ) (p : 𝟙_ C ⟶ H) :
    (stateRMul μ p ▷ H) ≫ μ = (H ◁ stateLMul μ p) ≫ μ := by
  unfold stateRMul stateLMul
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [assoc]
  have e : ((ρ_ H).inv ▷ H) ≫ ((H ◁ p) ▷ H) ≫ (α_ H H H).hom = (H ◁ (λ_ H).inv) ≫ (H ◁ (p ▷ H)) := by
    monoidal
  rw [reassoc_of% e]

/-- **The left and the right multiplications by orthogonal idempotent states are end cuts** (no centrality in the
host). -/
theorem RangeFrobenius.EndCuts.ofStates (assoc : (μ ▷ H) ≫ μ = (α_ H H H).hom ≫ (H ◁ μ) ≫ μ) {I : Type}
    (p : I → (𝟙_ C ⟶ H)) (hidem : ∀ i, p i ≫ stateLMul μ (p i) = p i)
    (horth : ∀ i k, i ≠ k → p i ≫ stateLMul μ (p k) = 0) :
    RangeFrobenius.EndCuts μ (fun i => stateLMul μ (p i)) (fun i => stateRMul μ (p i)) where
  hℓ i := by rw [stateLMul_comp assoc, hidem i]
  hr i := by rw [stateRMul_comp assoc, comp_stateRMul_eq, hidem i]
  hℓr i k := by
    show stateLMul μ (p i) ≫ stateRMul μ (p k) = stateRMul μ (p k) ≫ stateLMul μ (p i)
    conv_lhs => unfold stateRMul
    conv_rhs => unfold stateRMul
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, stateLMul_mul_left assoc]
    simp only [Category.assoc]
  hℓmu i := stateLMul_mul_left assoc (p i)
  hrmu i := stateRMul_mul_right assoc (p i)
  horth i k hik := by
    show (stateRMul μ (p i) ⊗ₘ stateLMul μ (p k)) ≫ μ = 0
    have hz : stateLMul μ (p k) ≫ stateLMul μ (p i) = 0 := by
      rw [stateLMul_comp assoc]
      rw [horth k i (Ne.symm hik), stateLMul_zero]
    rw [tensorHom_def', Category.assoc, whiskerRight_stateRMul_mul_eq assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      hz, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]

/-- **A passage natural for the product and passing a state literally is natural for the right multiplication by the
state**, on the passing leg. -/
theorem passage_natural_stateRMul_left {R : C} (m : H ⊗ R ⟶ R ⊗ H) (p : 𝟙_ C ⟶ H)
    (hmul : (μ ▷ R) ≫ m = (α_ H H R).hom ≫ (H ◁ m) ≫ (α_ H R H).inv ≫ (m ▷ H) ≫ (α_ R H H).hom ≫ (R ◁ μ))
    (hlit : (λ_ R).inv ≫ (p ▷ R) ≫ m = (ρ_ R).inv ≫ (R ◁ p)) :
    (stateRMul μ p ▷ R) ≫ m = m ≫ (R ◁ stateRMul μ p) := by
  have hp : (p ▷ R) ≫ m = (λ_ R).hom ≫ (ρ_ R).inv ≫ (R ◁ p) := by
    rw [← hlit]
    simp only [Iso.hom_inv_id_assoc]
  unfold stateRMul
  calc (((ρ_ H).inv ≫ (H ◁ p) ≫ μ) ▷ R) ≫ m
      = ((ρ_ H).inv ▷ R) ≫ ((H ◁ p) ▷ R) ≫ (α_ H H R).hom ≫ (H ◁ m) ≫ (α_ H R H).inv ≫ (m ▷ H) ≫
          (α_ R H H).hom ≫ (R ◁ μ) := by
        simp only [comp_whiskerRight, Category.assoc, hmul]
    _ = ((ρ_ H).inv ▷ R) ≫ (α_ H (𝟙_ C) R).hom ≫ (H ◁ ((p ▷ R) ≫ m)) ≫ (α_ H R H).inv ≫ (m ▷ H) ≫
          (α_ R H H).hom ≫ (R ◁ μ) := by
        rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = ((ρ_ H).inv ▷ R) ≫ (α_ H (𝟙_ C) R).hom ≫ (H ◁ ((λ_ R).hom ≫ (ρ_ R).inv)) ≫ (α_ H R (𝟙_ C)).inv ≫
          ((H ⊗ R) ◁ p) ≫ (m ▷ H) ≫ (α_ R H H).hom ≫ (R ◁ μ) := by
        rw [hp]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_right_assoc]
    _ = ((ρ_ H).inv ▷ R) ≫ (α_ H (𝟙_ C) R).hom ≫ (H ◁ ((λ_ R).hom ≫ (ρ_ R).inv)) ≫ (α_ H R (𝟙_ C)).inv ≫
          (m ▷ (𝟙_ C)) ≫ (α_ R H (𝟙_ C)).hom ≫ (R ◁ (H ◁ p)) ≫ (R ◁ μ) := by
        rw [whisker_exchange_assoc, associator_naturality_right_assoc]
    _ = m ≫ (R ◁ (ρ_ H).inv) ≫ (R ◁ (H ◁ p)) ≫ (R ◁ μ) := by
        monoidal
    _ = m ≫ (R ◁ ((ρ_ H).inv ≫ (H ◁ p) ≫ μ)) := by simp only [MonoidalCategory.whiskerLeft_comp]

/-- **A passage natural for the product on the passed leg and passing a state literally is natural for the right
multiplication by the state**, on the passed leg. -/
theorem passage_natural_stateRMul {R : C} (m : R ⊗ H ⟶ H ⊗ R) (p : 𝟙_ C ⟶ H)
    (hmul : (R ◁ μ) ≫ m = (α_ R H H).inv ≫ (m ▷ H) ≫ (α_ H R H).hom ≫ (H ◁ m) ≫ (α_ H H R).inv ≫ (μ ▷ R))
    (hlit : (ρ_ R).inv ≫ (R ◁ p) ≫ m = (λ_ R).inv ≫ (p ▷ R)) :
    (R ◁ stateRMul μ p) ≫ m = m ≫ (stateRMul μ p ▷ R) := by
  have hp : (R ◁ p) ≫ m = (ρ_ R).hom ≫ (λ_ R).inv ≫ (p ▷ R) := by
    rw [← hlit]
    simp only [Iso.hom_inv_id_assoc]
  unfold stateRMul
  calc (R ◁ ((ρ_ H).inv ≫ (H ◁ p) ≫ μ)) ≫ m
      = (R ◁ (ρ_ H).inv) ≫ (R ◁ (H ◁ p)) ≫ (α_ R H H).inv ≫ (m ▷ H) ≫ (α_ H R H).hom ≫ (H ◁ m) ≫
          (α_ H H R).inv ≫ (μ ▷ R) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hmul]
    _ = (R ◁ (ρ_ H).inv) ≫ (α_ R H (𝟙_ C)).inv ≫ (m ▷ (𝟙_ C)) ≫ ((H ⊗ R) ◁ p) ≫ (α_ H R H).hom ≫ (H ◁ m) ≫
          (α_ H H R).inv ≫ (μ ▷ R) := by
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    _ = (R ◁ (ρ_ H).inv) ≫ (α_ R H (𝟙_ C)).inv ≫ (m ▷ (𝟙_ C)) ≫ (α_ H R (𝟙_ C)).hom ≫ (H ◁ ((R ◁ p) ≫ m)) ≫
          (α_ H H R).inv ≫ (μ ▷ R) := by
        rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (R ◁ (ρ_ H).inv) ≫ (α_ R H (𝟙_ C)).inv ≫ (m ▷ (𝟙_ C)) ≫ (α_ H R (𝟙_ C)).hom ≫
          (H ◁ ((ρ_ R).hom ≫ (λ_ R).inv)) ≫ (α_ H (𝟙_ C) R).inv ≫ ((H ◁ p) ▷ R) ≫ (μ ▷ R) := by
        rw [hp]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_middle_assoc]
    _ = m ≫ ((ρ_ H).inv ▷ R) ≫ ((H ◁ p) ▷ R) ≫ (μ ▷ R) := by
        monoidal
    _ = m ≫ (((ρ_ H).inv ≫ (H ◁ p) ≫ μ) ▷ R) := by simp only [comp_whiskerRight]

/-- **A self-passage of the host, natural for the product on both legs and passing the states literally on both legs,
exchanges two two-sided cuts.** -/
theorem stateLetterCut_tensor_self (S : H ⊗ H ⟶ H ⊗ H) (p q : 𝟙_ C ⟶ H)
    (hmulL : (μ ▷ H) ≫ S = (α_ H H H).hom ≫ (H ◁ S) ≫ (α_ H H H).inv ≫ (S ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ μ))
    (hmulR : (H ◁ μ) ≫ S = (α_ H H H).inv ≫ (S ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ S) ≫ (α_ H H H).inv ≫ (μ ▷ H))
    (hlitL : (λ_ H).inv ≫ (p ▷ H) ≫ S = (ρ_ H).inv ≫ (H ◁ p))
    (hlitR : (ρ_ H).inv ≫ (H ◁ q) ≫ S = (λ_ H).inv ≫ (q ▷ H)) :
    ((stateLMul μ p ≫ stateRMul μ p) ⊗ₘ (stateLMul μ q ≫ stateRMul μ q)) ≫ S =
      S ≫ ((stateLMul μ q ≫ stateRMul μ q) ⊗ₘ (stateLMul μ p ≫ stateRMul μ p)) := by
  have a1 := passage_natural_mulState_left (μ := μ) S p hmulL hlitL
  have a2 := passage_natural_stateRMul_left (μ := μ) S p hmulL hlitL
  have b1 := passage_natural_mulState S μ q hmulR hlitR
  have b2 := passage_natural_stateRMul (μ := μ) S q hmulR hlitR
  have a : ((stateLMul μ p ≫ stateRMul μ p) ▷ H) ≫ S = S ≫ (H ◁ (stateLMul μ p ≫ stateRMul μ p)) := by
    rw [comp_whiskerRight, Category.assoc, a2, reassoc_of% a1, MonoidalCategory.whiskerLeft_comp]
  have b : (H ◁ (stateLMul μ q ≫ stateRMul μ q)) ≫ S = S ≫ ((stateLMul μ q ≫ stateRMul μ q) ▷ H) := by
    have b1' : (H ◁ stateLMul μ q) ≫ S = S ≫ (stateLMul μ q ▷ H) := b1
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, b2, reassoc_of% b1', comp_whiskerRight]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, b, reassoc_of% a, ← MonoidalCategory.tensorHom_def']

/-- **The passage of a pair through a letter by two crossings carries the cuts**:
`T = α (H ◁ S) α⁻¹ (S ▷ H) α` carries `(a ⊗ b) ⊗ c` to `c ⊗ (a ⊗ b)` when `S` exchanges `a ⊗ c` and `b ⊗ c`. -/
theorem pairCable_cut (S : H ⊗ H ⟶ H ⊗ H) (a b c : H ⟶ H) (hac : (a ⊗ₘ c) ≫ S = S ≫ (c ⊗ₘ a))
    (hbc : (b ⊗ₘ c) ≫ S = S ≫ (c ⊗ₘ b)) :
    ((a ⊗ₘ b) ⊗ₘ c) ≫ ((α_ H H H).hom ≫ (H ◁ S) ≫ (α_ H H H).inv ≫ (S ▷ H) ≫ (α_ H H H).hom) =
      ((α_ H H H).hom ≫ (H ◁ S) ≫ (α_ H H H).inv ≫ (S ▷ H) ≫ (α_ H H H).hom) ≫ (c ⊗ₘ (a ⊗ₘ b)) := by
  have h := pairCross_cut (𝟙 (H ⊗ H)) S a b c (by rw [Category.comp_id, Category.id_comp]) hac hbc
  simp only [id_whiskerRight, Category.id_comp] at h
  exact h

/-- The product of two letters cut at `i` lies in the range of the left cut at `i`. -/
theorem RangeFrobenius.EndCuts.cut_mul_ℓ {I : Type} {ℓ r : I → (H ⟶ H)} (E : RangeFrobenius.EndCuts μ ℓ r)
    (i k : I) :
    (RangeFrobenius.letterCut ℓ r i ⊗ₘ RangeFrobenius.letterCut ℓ r k) ≫ μ ≫ ℓ i =
      (RangeFrobenius.letterCut ℓ r i ⊗ₘ RangeFrobenius.letterCut ℓ r k) ≫ μ := by
  rw [← E.hℓmu i, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, E.letterCut_ℓ, Category.comp_id]

/-- **The product of pairs of a position pair lies in the range of the left cuts of that pair.** -/
theorem RangeFrobenius.EndCuts.pairMul_keep_left {I : Type} {ℓ r : I → (H ⟶ H)} (E : RangeFrobenius.EndCuts μ ℓ r)
    (T : (H ⊗ H) ⊗ H ⟶ H ⊗ (H ⊗ H))
    (hT : ∀ i j k, ((RangeFrobenius.letterCut ℓ r i ⊗ₘ RangeFrobenius.letterCut ℓ r j) ⊗ₘ
      RangeFrobenius.letterCut ℓ r k) ≫ T =
      T ≫ (RangeFrobenius.letterCut ℓ r k ⊗ₘ (RangeFrobenius.letterCut ℓ r i ⊗ₘ RangeFrobenius.letterCut ℓ r j)))
    (i j : I) :
    ((RangeFrobenius.letterCut ℓ r i ⊗ₘ RangeFrobenius.letterCut ℓ r j) ⊗ₘ
        (RangeFrobenius.letterCut ℓ r i ⊗ₘ RangeFrobenius.letterCut ℓ r j)) ≫ RangeFrobenius.pairMul T μ ≫
        (ℓ i ⊗ₘ ℓ j) =
      ((RangeFrobenius.letterCut ℓ r i ⊗ₘ RangeFrobenius.letterCut ℓ r j) ⊗ₘ
        (RangeFrobenius.letterCut ℓ r i ⊗ₘ RangeFrobenius.letterCut ℓ r j)) ≫ RangeFrobenius.pairMul T μ := by
  have e := RangeFrobenius.pairMul_cut T μ (RangeFrobenius.letterCut ℓ r i) (RangeFrobenius.letterCut ℓ r j)
    (RangeFrobenius.letterCut ℓ r i) (RangeFrobenius.letterCut ℓ r j) (hT i j i)
  rw [← Category.assoc, e]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom, Category.assoc, Category.assoc, E.cut_mul_ℓ i i, E.cut_mul_ℓ j j]

/-- **States summing to the unit of the vacuum are carried to states summing to the unit of the host**, for any
finite index type: with `η_H = k' η_X ι^*`, `k k' = 1` and `η_X ι^* ι = η_X`. -/
theorem incl_state_sum_fintype {X : C} {ι : H ⟶ X} {ιa : X ⟶ H} {k k' : ℂ} {J : Type*} [Fintype J] {ηH : 𝟙_ C ⟶ H}
    {ηX : 𝟙_ C ⟶ X} (hunit : ηH = k' • (ηX ≫ ιa)) (hk : k * k' = 1) (hη : ηX ≫ ιa ≫ ι = ηX) (p : J → (𝟙_ C ⟶ H))
    (hsum : ∑ i, p i = ηH) : ∑ i, k • (p i ≫ ι) = ηX := by
  rw [← Finset.smul_sum, ← Preadditive.sum_comp, hsum, hunit, Linear.smul_comp, smul_smul, hk, one_smul,
    Category.assoc, hη]

end SymPlGH.Evaluation.Odd.Structure
