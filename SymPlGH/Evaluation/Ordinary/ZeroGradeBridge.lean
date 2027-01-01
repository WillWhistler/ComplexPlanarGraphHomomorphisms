module

public import SymPlGH.Evaluation.Ordinary.ZeroGradeShift

/-!
# The passage of a state along the grades: the first step of the grade shift

Section 17, in a
preadditive linear monoidal category.

A code object `K` with points `p_a`, product `μ`, coproduct `Δ` and counit `ε`: when the coproduct
copies the points, the Frobenius law holds and `ε` is a counit, the product with a point is the
point times a functional, `μ (p_a ⊗ 1) = ε'_a p_a` with `ε'_a = ε μ (p_a ⊗ 1)` (`point_split`).

A reader `ρ : K ⊗ V → V` which is an action of `K` up to the scalar `κ`, with the opened
projectors `P̂_a = s λ⁻¹ (p_a ⊗ 1) ρ` resolving `V` and `s κ = 1`: if the passage of the strand past
a state `t` of `Y` reads through `K`, `R_t c = λ⁻¹ (σ ⊗ 1) α (1 ⊗ ρ)` for a state `σ` of `Y ⊗ K`,
then `R_t c = Σ_a P̂_a L_(τ_a)` with `τ_a = σ (1 ⊗ ε'_a) ρ_Y` (`passage_along_grades`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.ZeroGrade

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [Linear ℂ C] [MonoidalLinear ℂ C]

section Code

variable {K : C} (μ : K ⊗ K ⟶ K) (Δ : K ⟶ K ⊗ K) (ε : K ⟶ 𝟙_ C)

/-- The functional of a point: `ε'_q = ε μ (q ⊗ 1)`. -/
def pointFunctional (q : 𝟙_ C ⟶ K) : K ⟶ 𝟙_ C := (λ_ K).inv ≫ (q ▷ K) ≫ μ ≫ ε

/-- **The product with a copied point is the point times its functional**. -/
theorem point_split (frob : μ ≫ Δ = (Δ ▷ K) ≫ (α_ K K K).hom ≫ (K ◁ μ))
    (counit : Δ ≫ (K ◁ ε) ≫ (ρ_ K).hom = 𝟙 K) (q : 𝟙_ C ⟶ K)
    (copy : q ≫ Δ = (λ_ (𝟙_ C)).inv ≫ (q ⊗ₘ q)) :
    (λ_ K).inv ≫ (q ▷ K) ≫ μ = pointFunctional μ ε q ≫ q := by
  set y : 𝟙_ C ⊗ K ⟶ 𝟙_ C := (q ▷ K) ≫ μ ≫ ε with hy
  have step1 : (λ_ K).inv ≫ (q ▷ K) ≫ μ =
      (λ_ K).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (q ⊗ₘ q)) ▷ K) ≫ (α_ K K K).hom ≫ (K ◁ (μ ≫ ε)) ≫
        (ρ_ K).hom := by
    conv_lhs => rw [← Category.comp_id ((λ_ K).inv ≫ (q ▷ K) ≫ μ), ← counit]
    simp only [Category.assoc]
    rw [reassoc_of% frob, ← comp_whiskerRight_assoc, copy, MonoidalCategory.whiskerLeft_comp_assoc]
  have step2 : (((λ_ (𝟙_ C)).inv ≫ (q ⊗ₘ q)) ▷ K) ≫ (α_ K K K).hom ≫ (K ◁ (μ ≫ ε)) =
      ((λ_ (𝟙_ C)).inv ▷ K) ≫ (α_ (𝟙_ C) (𝟙_ C) K).hom ≫ (q ▷ (𝟙_ C ⊗ K)) ≫ (K ◁ y) := by
    rw [tensorHom_def, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      associator_naturality_left_assoc]
  have step3 : (q ▷ (𝟙_ C ⊗ K)) ≫ (K ◁ y) ≫ (ρ_ K).hom = (𝟙_ C ◁ y) ≫ (ρ_ (𝟙_ C)).hom ≫ q := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  rw [step1, reassoc_of% step2, step3]
  unfold pointFunctional
  rw [← hy]
  have coh : (λ_ K).inv ≫ ((λ_ (𝟙_ C)).inv ▷ K) ≫ (α_ (𝟙_ C) (𝟙_ C) K).hom =
      (λ_ K).inv ≫ (λ_ (𝟙_ C ⊗ K)).inv := by monoidal
  rw [reassoc_of% coh, ← leftUnitor_inv_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc, hy]
  simp only [Category.assoc]

end Code

section Reader

variable {K V Y : C} (ρ : K ⊗ V ⟶ V) (μ : K ⊗ K ⟶ K) {ι : Type} [Fintype ι]
  (p : ι → (𝟙_ C ⟶ K)) (sc : ℂ)

/-- The opened projector read through a point: `P̂_a = s λ⁻¹ (p_a ⊗ 1) ρ`. -/
def readProj (a : ι) : V ⟶ V := sc • ((λ_ V).inv ≫ (p a ▷ V) ≫ ρ)

/-- **The passage of a state along the grades** (Section 17): if the passage of the
strand past `t` reads through the code, it is `Σ_a P̂_a L_(τ_a)` with
`τ_a = s⁻¹ σ (1 ⊗ ε'_a) ρ_Y`. -/
theorem passage_along_grades (hs : sc ≠ 0)
    (action : (μ ▷ V) ≫ ρ = sc • ((α_ K K V).hom ≫ (K ◁ ρ) ≫ ρ))
    (f : ι → (K ⟶ 𝟙_ C)) (split : ∀ a, (λ_ K).inv ≫ (p a ▷ K) ≫ μ = f a ≫ p a)
    (resol : ∑ a, readProj ρ p sc a = 𝟙 V)
    {t : 𝟙_ C ⟶ Y} (c : V ⊗ Y ⟶ Y ⊗ V) (σ : 𝟙_ C ⟶ Y ⊗ K)
    (hpass : stR t V ≫ c = (λ_ V).inv ≫ (σ ▷ V) ≫ (α_ Y K V).hom ≫ (Y ◁ ρ)) :
    stR t V ≫ c = ∑ a, readProj ρ p sc a ≫
      stL (sc⁻¹ • (σ ≫ (Y ◁ f a) ≫ (ρ_ Y).hom)) V := by
  -- the reader followed by a projector
  have rp : ∀ a, ρ ≫ readProj ρ p sc a = (f a ▷ V) ≫ (λ_ V).hom ≫ (sc⁻¹ • readProj ρ p sc a) := by
    intro a
    have act : (K ◁ ρ) ≫ ρ = sc⁻¹ • ((α_ K K V).inv ≫ (μ ▷ V) ≫ ρ) := by
      rw [action, Linear.comp_smul, Iso.inv_hom_id_assoc, smul_smul, inv_mul_cancel₀ hs, one_smul]
    have coh : (λ_ (K ⊗ V)).inv ≫ (p a ▷ (K ⊗ V)) ≫ (α_ K K V).inv =
        ((λ_ K).inv ≫ (p a ▷ K)) ▷ V := by
      rw [associator_inv_naturality_left, comp_whiskerRight]
      monoidal
    unfold readProj
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul, Linear.comp_smul, Iso.hom_inv_id_assoc,
      leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, act, Linear.comp_smul,
      Linear.comp_smul, smul_smul, mul_inv_cancel₀ hs, one_smul, reassoc_of% coh,
      ← comp_whiskerRight_assoc, Category.assoc, split, comp_whiskerRight_assoc]
  have term : ∀ a, (λ_ V).inv ≫ (σ ▷ V) ≫ (α_ Y K V).hom ≫ (Y ◁ (ρ ≫ readProj ρ p sc a)) =
      readProj ρ p sc a ≫ stL (sc⁻¹ • (σ ≫ (Y ◁ f a) ≫ (ρ_ Y).hom)) V := by
    intro a
    rw [stL_natural, rp]
    unfold stL
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      Linear.smul_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 1
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, triangle_assoc,
      ← comp_whiskerRight_assoc]
    simp only [Category.assoc]
  have hY : Y ◁ ρ = ∑ a, Y ◁ (ρ ≫ readProj ρ p sc a) := by
    rw [← whiskerLeft_sum, ← Preadditive.comp_sum, resol, Category.comp_id]
  rw [hpass, hY, Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun a _ => term a

end Reader

section Package

variable {Γ : Type} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- **The letter case of the grade shift from the reader** (the inputs as the text lists them): the code
`K` with points copied by the coproduct, the Frobenius law and the counit; the reader an action of
the code with `P̂_a = s λ⁻¹ (p_a ⊗ 1) ρ` the grade projectors of the strand, orthogonal and
resolving it; the product `m` of the strand associative with unit `η`, natural for the crossing,
carrying `V_a V_b` into `V_(a b)`, with a state `e_g` of first grade `g` and product `η` for every
`g`; `P_a η = [a = 1] η` with a costate `ε` of `η`; the unit flip of `t`; and the passage of the
strand past `t` reading through the code. Then the passage shifts a family of states `τ` with
`τ 1 = t` by the grade of the strand. -/
theorem letter_shift_of_reader {V Y K : C} (c : V ⊗ Y ⟶ Y ⊗ V) (m : V ⊗ V ⟶ V)
    (η : 𝟙_ C ⟶ V) (εV : V ⟶ 𝟙_ C) (ρ : K ⊗ V ⟶ V) (μ : K ⊗ K ⟶ K) (Δ : K ⟶ K ⊗ K)
    (ε : K ⟶ 𝟙_ C) (p : Γ → (𝟙_ C ⟶ K)) (sc : ℂ) (hs : sc ≠ 0)
    (frob : μ ≫ Δ = (Δ ▷ K) ≫ (α_ K K K).hom ≫ (K ◁ μ))
    (counit : Δ ≫ (K ◁ ε) ≫ (ρ_ K).hom = 𝟙 K)
    (copy : ∀ a, p a ≫ Δ = (λ_ (𝟙_ C)).inv ≫ (p a ⊗ₘ p a))
    (action : (μ ▷ V) ≫ ρ = sc • ((α_ K K V).hom ≫ (K ◁ ρ) ≫ ρ))
    (hmul : ∀ a b, readProj ρ p sc a ≫ readProj ρ p sc b = if a = b then readProj ρ p sc a else 0)
    (resol : ∑ a, readProj ρ p sc a = 𝟙 V)
    (copyNat : (m ▷ Y) ≫ c = (α_ V V Y).hom ≫ (V ◁ c) ≫ (α_ V Y V).inv ≫ (c ▷ V) ≫
      (α_ Y V V).hom ≫ (Y ◁ m))
    (fusion : ∀ a b d, (readProj ρ p sc a ⊗ₘ readProj ρ p sc b) ≫ m ≫ readProj ρ p sc d =
      if d = a * b then (readProj ρ p sc a ⊗ₘ readProj ρ p sc b) ≫ m else 0)
    (unitR : (ρ_ V).inv ≫ (V ◁ η) ≫ m = 𝟙 V)
    (assoc : (α_ V V V).inv ≫ (m ▷ V) ≫ m = (V ◁ m) ≫ m)
    (eg : Γ → (𝟙_ C ⟶ V ⊗ V)) (heg₁ : ∀ g, eg g ≫ (readProj ρ p sc g ▷ V) = eg g)
    (heg₂ : ∀ g, eg g ≫ m = η) (hηε : η ≫ εV = 𝟙 _)
    (hηP : ∀ a, η ≫ readProj ρ p sc a = if a = 1 then η else 0)
    {t : 𝟙_ C ⟶ Y} (flip : η ≫ stR t V ≫ c = η ≫ stL t V) (σ : 𝟙_ C ⟶ Y ⊗ K)
    (hpass : stR t V ≫ c = (λ_ V).inv ≫ (σ ▷ V) ≫ (α_ Y K V).hom ≫ (Y ◁ ρ)) :
    ∃ τ : Γ → (𝟙_ C ⟶ Y), τ 1 = t ∧
      ∀ b g, readProj ρ p sc b ≫ stR (τ g) V ≫ c = readProj ρ p sc b ≫ stL (τ (b * g)) V := by
  set τ : Γ → (𝟙_ C ⟶ Y) := fun a => sc⁻¹ • (σ ≫ (Y ◁ pointFunctional μ ε (p a)) ≫ (ρ_ Y).hom)
  have bridge : stR t V ≫ c = ∑ a, readProj ρ p sc a ≫ stL (τ a) V :=
    passage_along_grades ρ μ p sc hs action (fun a => pointFunctional μ ε (p a))
      (fun a => point_split μ Δ ε frob counit (p a) (copy a)) resol c σ hpass
  refine ⟨τ, tau_one (readProj ρ p sc) c η εV hηε hηP τ flip bridge, fun b g => ?_⟩
  exact letter_shift (readProj ρ p sc) c m hmul copyNat fusion
    (fun g' Δ' Δ'' h => cancel_of_unit (readProj ρ p sc) m g' η unitR assoc (eg g') (heg₁ g')
      (heg₂ g') Δ' Δ'' h) τ bridge b g

end Package

end SymPlGH.Evaluation.Ordinary.ZeroGrade
