module

public import SymPlGH.Evaluation.Odd.Structure.PairCutPassage
public import SymPlGH.Evaluation.Odd.Structure.PairBlockCuts

/-!
# The cuts of a host by central states and their laws (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z`, and the `Z` controls are kept by the
crossings; a vector that the host passes literally; the module laws of `Λ`).

For a host `H` with an associative product `μ` and states `p_i` (idempotent, orthogonal and central), the cuts are the
left multiplications `Q_i = stateLMul μ p_i`:

* `stateCut_endCuts`: **the cuts are end cuts on both ends** (`EndCuts.ofCentral`), so `letterCut Q Q i = Q i`;
* `passage_natural_mulState_left`, `stateCut_tensor_self`: **a passage of the host through itself, natural for the
  product on both legs and passing each state literally on both legs, exchanges two cuts**;
* `stateCut_comm_of_module`: **a map with the left module law that fixes the state commutes with its cut** (`Λ`);
* `stateCut_whiskerRight_comm`, `stateRMul_whiskerLeft_comm`, `stateCut_pair_comm`: **a map of the pair with the
  module laws of the vacuum on both legs commutes with the cuts of the pair by states in the range of the vacuum**
  (`T₀`).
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

/-- **The cuts by idempotent orthogonal central states are end cuts on both ends.** -/
theorem stateCut_endCuts (assoc : (μ ▷ H) ≫ μ = (α_ H H H).hom ≫ (H ◁ μ) ≫ μ) {I : Type} (p : I → (𝟙_ C ⟶ H))
    (hidem : ∀ i, p i ≫ stateLMul μ (p i) = p i) (horth : ∀ i k, i ≠ k → p i ≫ stateLMul μ (p k) = 0)
    (hcen : ∀ i, stateLMul μ (p i) = stateRMul μ (p i)) :
    RangeFrobenius.EndCuts μ (fun i => stateLMul μ (p i)) (fun i => stateLMul μ (p i)) := by
  refine RangeFrobenius.EndCuts.ofCentral (fun i => stateLMul μ (p i)) (fun i => ?_) (fun i k hik => ?_)
    (fun i => stateLMul_mul_left assoc (p i)) (fun i => ?_)
  · show stateLMul μ (p i) ≫ stateLMul μ (p i) = stateLMul μ (p i)
    rw [stateLMul_comp assoc, hidem i]
  · show stateLMul μ (p i) ≫ stateLMul μ (p k) = 0
    rw [stateLMul_comp assoc, horth i k hik, stateLMul_zero]
  · show (H ◁ stateLMul μ (p i)) ≫ μ = μ ≫ stateLMul μ (p i)
    rw [hcen i]
    exact stateRMul_mul_right assoc (p i)

/-- **The letter cut of central cuts is the cut.** -/
theorem stateCut_letterCut (assoc : (μ ▷ H) ≫ μ = (α_ H H H).hom ≫ (H ◁ μ) ≫ μ) {I : Type} (p : I → (𝟙_ C ⟶ H))
    (hidem : ∀ i, p i ≫ stateLMul μ (p i) = p i) (i : I) :
    RangeFrobenius.letterCut (fun i => stateLMul μ (p i)) (fun i => stateLMul μ (p i)) i = stateLMul μ (p i) := by
  show stateLMul μ (p i) ≫ stateLMul μ (p i) = stateLMul μ (p i)
  rw [stateLMul_comp assoc, hidem i]

/-- **A passage of the host natural for its product and passing a state literally is natural for the cut**, on the
passing leg: `(Q ▷ R) ≫ m = m ≫ (R ◁ Q)`. -/
theorem passage_natural_mulState_left {R : C} (m : H ⊗ R ⟶ R ⊗ H) (p : 𝟙_ C ⟶ H)
    (hmul : (μ ▷ R) ≫ m = (α_ H H R).hom ≫ (H ◁ m) ≫ (α_ H R H).inv ≫ (m ▷ H) ≫ (α_ R H H).hom ≫ (R ◁ μ))
    (hlit : (λ_ R).inv ≫ (p ▷ R) ≫ m = (ρ_ R).inv ≫ (R ◁ p)) :
    (stateLMul μ p ▷ R) ≫ m = m ≫ (R ◁ stateLMul μ p) := by
  have hp : (p ▷ R) ≫ m = (λ_ R).hom ≫ (ρ_ R).inv ≫ (R ◁ p) := by
    rw [← hlit]
    simp only [Iso.hom_inv_id_assoc]
  unfold stateLMul
  calc (((λ_ H).inv ≫ (p ▷ H) ≫ μ) ▷ R) ≫ m
      = ((λ_ H).inv ▷ R) ≫ ((p ▷ H) ▷ R) ≫ (α_ H H R).hom ≫ (H ◁ m) ≫ (α_ H R H).inv ≫ (m ▷ H) ≫
          (α_ R H H).hom ≫ (R ◁ μ) := by
        simp only [comp_whiskerRight, Category.assoc, hmul]
    _ = ((λ_ H).inv ▷ R) ≫ (α_ (𝟙_ C) H R).hom ≫ ((𝟙_ C) ◁ m) ≫ (p ▷ (R ⊗ H)) ≫ (α_ H R H).inv ≫ (m ▷ H) ≫
          (α_ R H H).hom ≫ (R ◁ μ) := by
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    _ = ((λ_ H).inv ▷ R) ≫ (α_ (𝟙_ C) H R).hom ≫ ((𝟙_ C) ◁ m) ≫ (α_ (𝟙_ C) R H).inv ≫ (((p ▷ R) ≫ m) ▷ H) ≫
          (α_ R H H).hom ≫ (R ◁ μ) := by
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
    _ = ((λ_ H).inv ▷ R) ≫ (α_ (𝟙_ C) H R).hom ≫ ((𝟙_ C) ◁ m) ≫ (α_ (𝟙_ C) R H).inv ≫
          (((λ_ R).hom ≫ (ρ_ R).inv) ▷ H) ≫ ((R ◁ p) ▷ H) ≫ (α_ R H H).hom ≫ (R ◁ μ) := by
        rw [hp]
        simp only [comp_whiskerRight, Category.assoc]
    _ = m ≫ (R ◁ (λ_ H).inv) ≫ (R ◁ (p ▷ H)) ≫ (R ◁ μ) := by
        monoidal
    _ = m ≫ (R ◁ ((λ_ H).inv ≫ (p ▷ H) ≫ μ)) := by simp only [whiskerLeft_comp]

/-- **A self-passage of the host, natural for the product and passing each state literally on both legs, exchanges
two cuts.** -/
theorem stateCut_tensor_self (S : H ⊗ H ⟶ H ⊗ H) (p q : 𝟙_ C ⟶ H)
    (hmulL : (μ ▷ H) ≫ S = (α_ H H H).hom ≫ (H ◁ S) ≫ (α_ H H H).inv ≫ (S ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ μ))
    (hmulR : (H ◁ μ) ≫ S = (α_ H H H).inv ≫ (S ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ S) ≫ (α_ H H H).inv ≫ (μ ▷ H))
    (hlitL : (λ_ H).inv ≫ (p ▷ H) ≫ S = (ρ_ H).inv ≫ (H ◁ p))
    (hlitR : (ρ_ H).inv ≫ (H ◁ q) ≫ S = (λ_ H).inv ≫ (q ▷ H)) :
    (stateLMul μ p ⊗ₘ stateLMul μ q) ≫ S = S ≫ (stateLMul μ q ⊗ₘ stateLMul μ p) := by
  have a : (stateLMul μ p ▷ H) ≫ S = S ≫ (H ◁ stateLMul μ p) := passage_natural_mulState_left (μ := μ) S p hmulL hlitL
  have b : (H ◁ stateLMul μ q) ≫ S = S ≫ (stateLMul μ q ▷ H) := passage_natural_mulState S μ q hmulR hlitR
  rw [MonoidalCategory.tensorHom_def, Category.assoc, b, reassoc_of% a, ← MonoidalCategory.tensorHom_def']

/-- **A map with the left module law that fixes a state commutes with its cut** (Lemma 15.17). -/
theorem stateCut_comm_of_module (Λ : H ⟶ H) (hmod : ((Λ ⊗ₘ 𝟙 H) ≫ μ) ≫ Λ = (Λ ⊗ₘ Λ) ≫ μ) (p : 𝟙_ C ⟶ H)
    (hp : p ≫ Λ = p) : stateLMul μ p ≫ Λ = Λ ≫ stateLMul μ p := by
  have e1 : (p ▷ H) = (p ▷ H) ≫ (Λ ⊗ₘ 𝟙 H) := by
    rw [tensorHom_id, ← comp_whiskerRight, hp]
  have e2 : (p ▷ H) ≫ (Λ ⊗ₘ Λ) = ((𝟙_ C) ◁ Λ) ≫ (p ▷ H) := by
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp]
    simp only [Category.id_comp, Category.comp_id]
  unfold stateLMul
  calc ((λ_ H).inv ≫ (p ▷ H) ≫ μ) ≫ Λ = (λ_ H).inv ≫ (p ▷ H) ≫ (((Λ ⊗ₘ 𝟙 H) ≫ μ) ≫ Λ) := by
        conv_lhs => rw [e1]
        simp only [Category.assoc]
    _ = (λ_ H).inv ≫ ((p ▷ H) ≫ (Λ ⊗ₘ Λ)) ≫ μ := by rw [hmod]; simp only [Category.assoc]
    _ = Λ ≫ (λ_ H).inv ≫ (p ▷ H) ≫ μ := by
        rw [e2]
        simp only [Category.assoc]
        rw [← leftUnitor_inv_naturality_assoc]

/-- **A map of the pair with the left module law of the vacuum commutes with the cut of the first letter by a state
in the range of the vacuum.** -/
theorem stateCut_whiskerRight_comm (E : H ⟶ H) (T₀ : H ⊗ H ⟶ H ⊗ H)
    (hT : (((E ⊗ₘ 𝟙 H) ≫ μ) ⊗ₘ 𝟙 H) ≫ T₀ = (α_ H H H).hom ≫ (E ⊗ₘ T₀) ≫ (α_ H H H).inv ≫ (μ ⊗ₘ 𝟙 H))
    (p : 𝟙_ C ⟶ H) (hp : p ≫ E = p) : (stateLMul μ p ▷ H) ≫ T₀ = T₀ ≫ (stateLMul μ p ▷ H) := by
  have h0 : stateLMul μ p = (λ_ H).inv ≫ (p ▷ H) ≫ (E ⊗ₘ 𝟙 H) ≫ μ := by
    unfold stateLMul
    rw [tensorHom_id, ← comp_whiskerRight_assoc, hp]
  have e2 : (α_ (𝟙_ C) H H).hom ≫ (p ▷ (H ⊗ H)) ≫ (E ⊗ₘ T₀) =
      (α_ (𝟙_ C) H H).hom ≫ ((𝟙_ C) ◁ T₀) ≫ (p ▷ (H ⊗ H)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, hp, Category.id_comp, MonoidalCategory.tensorHom_def', tensorHom_id]
  calc (stateLMul μ p ▷ H) ≫ T₀
      = ((λ_ H).inv ▷ H) ≫ ((p ▷ H) ▷ H) ≫ ((((E ⊗ₘ 𝟙 H) ≫ μ) ⊗ₘ 𝟙 H) ≫ T₀) := by
        rw [h0, tensorHom_id (_ ≫ μ)]
        simp only [comp_whiskerRight, Category.assoc]
    _ = ((λ_ H).inv ▷ H) ≫ (α_ (𝟙_ C) H H).hom ≫ (p ▷ (H ⊗ H)) ≫ (E ⊗ₘ T₀) ≫ (α_ H H H).inv ≫ (μ ⊗ₘ 𝟙 H) := by
        rw [hT, associator_naturality_left_assoc]
    _ = ((λ_ H).inv ▷ H) ≫ (α_ (𝟙_ C) H H).hom ≫ ((𝟙_ C) ◁ T₀) ≫ (p ▷ (H ⊗ H)) ≫ (α_ H H H).inv ≫
          (μ ⊗ₘ 𝟙 H) := by
        rw [reassoc_of% e2]
    _ = T₀ ≫ (stateLMul μ p ▷ H) := by
        unfold stateLMul
        simp only [tensorHom_id, comp_whiskerRight]
        monoidal

/-- **A map of the pair with the right module law of the vacuum commutes with the right multiplication of the second
letter by a state in the range of the vacuum.** -/
theorem stateRMul_whiskerLeft_comm (E : H ⟶ H) (T₀ : H ⊗ H ⟶ H ⊗ H)
    (hT : (𝟙 H ⊗ₘ ((𝟙 H ⊗ₘ E) ≫ μ)) ≫ T₀ = (α_ H H H).inv ≫ (T₀ ⊗ₘ E) ≫ (α_ H H H).hom ≫ (𝟙 H ⊗ₘ μ))
    (p : 𝟙_ C ⟶ H) (hp : p ≫ E = p) : (H ◁ stateRMul μ p) ≫ T₀ = T₀ ≫ (H ◁ stateRMul μ p) := by
  have h0 : stateRMul μ p = (ρ_ H).inv ≫ (H ◁ p) ≫ (𝟙 H ⊗ₘ E) ≫ μ := by
    unfold stateRMul
    rw [id_tensorHom, ← whiskerLeft_comp_assoc, hp]
  have e2 : (α_ H H (𝟙_ C)).inv ≫ ((H ⊗ H) ◁ p) ≫ (T₀ ⊗ₘ E) =
      (α_ H H (𝟙_ C)).inv ≫ (T₀ ▷ (𝟙_ C)) ≫ ((H ⊗ H) ◁ p) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, hp, Category.id_comp, MonoidalCategory.tensorHom_def,
      id_tensorHom]
  calc (H ◁ stateRMul μ p) ≫ T₀
      = (H ◁ (ρ_ H).inv) ≫ (H ◁ (H ◁ p)) ≫ ((𝟙 H ⊗ₘ ((𝟙 H ⊗ₘ E) ≫ μ)) ≫ T₀) := by
        rw [h0]
        simp only [id_tensorHom, whiskerLeft_comp, Category.assoc]
    _ = (H ◁ (ρ_ H).inv) ≫ (α_ H H (𝟙_ C)).inv ≫ ((H ⊗ H) ◁ p) ≫ (T₀ ⊗ₘ E) ≫ (α_ H H H).hom ≫ (𝟙 H ⊗ₘ μ) := by
        rw [hT, associator_inv_naturality_right_assoc]
    _ = (H ◁ (ρ_ H).inv) ≫ (α_ H H (𝟙_ C)).inv ≫ (T₀ ▷ (𝟙_ C)) ≫ ((H ⊗ H) ◁ p) ≫ (α_ H H H).hom ≫
          (𝟙 H ⊗ₘ μ) := by
        rw [reassoc_of% e2]
    _ = T₀ ≫ (H ◁ stateRMul μ p) := by
        unfold stateRMul
        simp only [id_tensorHom, whiskerLeft_comp]
        monoidal

/-- **A map of the pair with the module laws of the vacuum on both legs commutes with the cuts of the pair** by central
states in the range of the vacuum. -/
theorem stateCut_pair_comm (E : H ⟶ H) (T₀ : H ⊗ H ⟶ H ⊗ H)
    (hTL : (((E ⊗ₘ 𝟙 H) ≫ μ) ⊗ₘ 𝟙 H) ≫ T₀ = (α_ H H H).hom ≫ (E ⊗ₘ T₀) ≫ (α_ H H H).inv ≫ (μ ⊗ₘ 𝟙 H))
    (hTR : (𝟙 H ⊗ₘ ((𝟙 H ⊗ₘ E) ≫ μ)) ≫ T₀ = (α_ H H H).inv ≫ (T₀ ⊗ₘ E) ≫ (α_ H H H).hom ≫ (𝟙 H ⊗ₘ μ))
    (p q : 𝟙_ C ⟶ H) (hp : p ≫ E = p) (hq : q ≫ E = q) (hcq : stateLMul μ q = stateRMul μ q) :
    (stateLMul μ p ⊗ₘ stateLMul μ q) ≫ T₀ = T₀ ≫ (stateLMul μ p ⊗ₘ stateLMul μ q) := by
  have a := stateCut_whiskerRight_comm E T₀ hTL p hp
  have b := stateRMul_whiskerLeft_comm E T₀ hTR q hq
  rw [← hcq] at b
  rw [MonoidalCategory.tensorHom_def, Category.assoc, b, reassoc_of% a]

end SymPlGH.Evaluation.Odd.Structure
