module

public import SymPlGH.Evaluation.Odd.Fine.HostTwist
public import SymPlGH.Evaluation.Odd.Structure.MateAdjointMirror

/-!
# The charts of the two blocks of a twisted host are their own mirrors (Lemma 15.17)

See Lemma 15.17.

Let the host `A ⊗ B` carry the twisted product `twist A B φ ≫ (m_A ⊗ m_B)` and the unit `η_A ⊗ η_B`, so that its
Frobenius cap is `twist A B φ ≫ (m_A ⊗ m_B) ≫ (η_A† ⊗ η_B†)`. When the passage `φ` lets the units through and the units
are units of the products, inserting the unit of one block into the other leg of the host cap gives the cap of the
other block (`hostCap_whiskerLeft_true`, `hostCap_whiskerLeft_false`). So when a chart `ψ : A ⊗ B ⟶ Z` intertwines
the host cap with a cap of `Z` on the other leg, the chart of each block, `ψ` after the unit of the other block, bent
through the cap of its own block, is its adjoint bent through the cap of `Z` (`blockChart_mirror_true`,
`blockChart_mirror_false`): the chart of each block is the adjoint of its own mate (`mateAdjoint_self_of_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Fine

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

variable {A B : C} (ηA : 𝟙_ C ⟶ A) (ηB : 𝟙_ C ⟶ B) (mA : A ⊗ A ⟶ A) (mB : B ⊗ B ⟶ B) (φ : B ⊗ A ⟶ A ⊗ B)

/-- **The unit of the second block inserted into the other leg of the host cap** gives the cap of the first
block. -/
theorem hostCap_whiskerLeft_true (hB : (ρ_ B).inv ≫ (B ◁ ηB) ≫ mB = 𝟙 B)
    (hφB : φ ≫ (A ◁ d.adjoint ηB) = (d.adjoint ηB ▷ A) ≫ (λ_ A).hom ≫ (ρ_ A).inv) :
    ((A ⊗ B) ◁ ((ρ_ A).inv ≫ (A ◁ ηB))) ≫ twist A B φ ≫ (mA ⊗ₘ mB) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫
        (λ_ (𝟙_ C)).hom =
      (((A ◁ d.adjoint ηB) ≫ (ρ_ A).hom) ▷ A) ≫ mA ≫ d.adjoint ηA := by
  have hB' : (B ◁ ηB) ≫ mB = (ρ_ B).hom := by
    rw [← Category.id_comp ((B ◁ ηB) ≫ mB), ← Iso.hom_inv_id (ρ_ B), Category.assoc, hB, Category.comp_id]
  have ex : (mA ▷ B) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) = ((A ⊗ A) ◁ d.adjoint ηB) ≫ ((mA ≫ d.adjoint ηA) ▷ 𝟙_ C) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      MonoidalCategory.tensorHom_def']
  unfold twist
  rw [MonoidalCategory.tensorHom_def' mA mB]
  calc _ = ((A ⊗ B) ◁ (ρ_ A).inv) ≫ (α_ A B (A ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ B A (𝟙_ C)).inv) ≫
        (A ◁ ((B ⊗ A) ◁ ηB)) ≫ (A ◁ (φ ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫
        ((A ⊗ A) ◁ mB) ≫ (mA ▷ B) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom := by
        monoidal
    _ = ((A ⊗ B) ◁ (ρ_ A).inv) ≫ (α_ A B (A ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ B A (𝟙_ C)).inv) ≫
        (A ◁ (φ ▷ 𝟙_ C)) ≫ (A ◁ ((A ⊗ B) ◁ ηB)) ≫ (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫
        ((A ⊗ A) ◁ mB) ≫ (mA ▷ B) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc A ((B ⊗ A) ◁ ηB) (φ ▷ B), whisker_exchange φ ηB,
          MonoidalCategory.whiskerLeft_comp_assoc]
    _ = ((A ⊗ B) ◁ (ρ_ A).inv) ≫ (α_ A B (A ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ B A (𝟙_ C)).inv) ≫
        (A ◁ (φ ▷ 𝟙_ C)) ≫ (A ◁ (α_ A B (𝟙_ C)).hom) ≫ (α_ A A (B ⊗ 𝟙_ C)).inv ≫
        ((A ⊗ A) ◁ ((B ◁ ηB) ≫ mB)) ≫ (mA ▷ B) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom := by
        monoidal
    _ = ((A ⊗ B) ◁ (ρ_ A).inv) ≫ (α_ A B (A ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ B A (𝟙_ C)).inv) ≫
        (A ◁ ((φ ≫ (A ◁ d.adjoint ηB)) ▷ 𝟙_ C)) ≫ (A ◁ (α_ A (𝟙_ C) (𝟙_ C)).hom) ≫
        (α_ A A (𝟙_ C ⊗ 𝟙_ C)).inv ≫ ((A ⊗ A) ◁ (λ_ (𝟙_ C)).hom) ≫ ((mA ≫ d.adjoint ηA) ▷ 𝟙_ C) ≫
        (λ_ (𝟙_ C)).hom := by
        rw [hB', reassoc_of% ex]; monoidal
    _ = _ := by
        rw [hφB]; monoidal

/-- **The unit of the first block inserted into the other leg of the host cap** gives the cap of the second
block. -/
theorem hostCap_whiskerLeft_false (hA : (ρ_ A).inv ≫ (A ◁ ηA) ≫ mA = 𝟙 A)
    (hφA : (B ◁ ηA) ≫ φ = (ρ_ B).hom ≫ (λ_ B).inv ≫ (ηA ▷ B)) :
    ((A ⊗ B) ◁ ((λ_ B).inv ≫ (ηA ▷ B))) ≫ twist A B φ ≫ (mA ⊗ₘ mB) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫
        (λ_ (𝟙_ C)).hom =
      (((d.adjoint ηA ▷ B) ≫ (λ_ B).hom) ▷ B) ≫ mB ≫ d.adjoint ηB := by
  have hA' : (A ◁ ηA) ≫ mA = (ρ_ A).hom := by
    rw [← Category.id_comp ((A ◁ ηA) ≫ mA), ← Iso.hom_inv_id (ρ_ A), Category.assoc, hA, Category.comp_id]
  have ex2 : (A ◁ mB) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) =
      (d.adjoint ηA ▷ (B ⊗ B)) ≫ (𝟙_ C ◁ (mB ≫ d.adjoint ηB)) := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      MonoidalCategory.tensorHom_def]
  unfold twist
  rw [MonoidalCategory.tensorHom_def mA mB]
  calc _ = ((A ⊗ B) ◁ (λ_ B).inv) ≫ (α_ A B (𝟙_ C ⊗ B)).hom ≫ (A ◁ (α_ B (𝟙_ C) B).inv) ≫
        (A ◁ (((B ◁ ηA) ≫ φ) ▷ B)) ≫ (A ◁ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫
        (mA ▷ (B ⊗ B)) ≫ (A ◁ mB) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom := by
        monoidal
    _ = ((A ⊗ B) ◁ (λ_ B).inv) ≫ (α_ A B (𝟙_ C ⊗ B)).hom ≫ (A ◁ (α_ B (𝟙_ C) B).inv) ≫
        (A ◁ (((ρ_ B).hom ≫ (λ_ B).inv) ▷ B)) ≫ (A ◁ (α_ (𝟙_ C) B B).hom) ≫ (α_ A (𝟙_ C) (B ⊗ B)).inv ≫
        (((A ◁ ηA) ≫ mA) ▷ (B ⊗ B)) ≫ (A ◁ mB) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom := by
        rw [hφA]; monoidal
    _ = _ := by
        rw [hA', reassoc_of% ex2]; monoidal

variable {Z : C} (ψ : A ⊗ B ⟶ Z) (capZ : Z ⊗ Z ⟶ 𝟙_ C)

/-- **The chart of the first block is its own mirror.** -/
theorem blockChart_mirror_true (hB : (ρ_ B).inv ≫ (B ◁ ηB) ≫ mB = 𝟙 B)
    (hφB : φ ≫ (A ◁ d.adjoint ηB) = (d.adjoint ηB ▷ A) ≫ (λ_ A).hom ≫ (ρ_ A).inv)
    (hI : (Z ◁ ψ) ≫ capZ = (d.adjoint ψ ▷ (A ⊗ B)) ≫ twist A B φ ≫ (mA ⊗ₘ mB) ≫
      (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom) :
    (d.adjoint ((ρ_ A).inv ≫ (A ◁ ηB) ≫ ψ) ▷ A) ≫ mA ≫ d.adjoint ηA =
      (Z ◁ ((ρ_ A).inv ≫ (A ◁ ηB) ≫ ψ)) ≫ capZ := by
  have hρ : d.adjoint (ρ_ A).inv = (ρ_ A).hom := by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have hF : d.adjoint ((ρ_ A).inv ≫ (A ◁ ηB) ≫ ψ) = d.adjoint ψ ≫ (A ◁ d.adjoint ηB) ≫ (ρ_ A).hom := by
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, hρ, Category.assoc]
  have hK := hostCap_whiskerLeft_true d ηA ηB mA mB φ hB hφB
  calc _ = (d.adjoint ψ ▷ A) ≫ (((A ◁ d.adjoint ηB) ≫ (ρ_ A).hom) ▷ A) ≫ mA ≫ d.adjoint ηA := by
        rw [hF]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (d.adjoint ψ ▷ A) ≫ ((A ⊗ B) ◁ ((ρ_ A).inv ≫ (A ◁ ηB))) ≫ twist A B φ ≫ (mA ⊗ₘ mB) ≫
        (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom := by rw [hK]
    _ = (Z ◁ ((ρ_ A).inv ≫ (A ◁ ηB))) ≫ (d.adjoint ψ ▷ (A ⊗ B)) ≫ twist A B φ ≫ (mA ⊗ₘ mB) ≫
        (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom := by rw [whisker_exchange_assoc]
    _ = _ := by rw [← hI]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The chart of the second block is its own mirror.** -/
theorem blockChart_mirror_false (hA : (ρ_ A).inv ≫ (A ◁ ηA) ≫ mA = 𝟙 A)
    (hφA : (B ◁ ηA) ≫ φ = (ρ_ B).hom ≫ (λ_ B).inv ≫ (ηA ▷ B))
    (hI : (Z ◁ ψ) ≫ capZ = (d.adjoint ψ ▷ (A ⊗ B)) ≫ twist A B φ ≫ (mA ⊗ₘ mB) ≫
      (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom) :
    (d.adjoint ((λ_ B).inv ≫ (ηA ▷ B) ≫ ψ) ▷ B) ≫ mB ≫ d.adjoint ηB =
      (Z ◁ ((λ_ B).inv ≫ (ηA ▷ B) ≫ ψ)) ≫ capZ := by
  have hlu : d.adjoint (λ_ B).inv = (λ_ B).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have hF : d.adjoint ((λ_ B).inv ≫ (ηA ▷ B) ≫ ψ) = d.adjoint ψ ≫ (d.adjoint ηA ▷ B) ≫ (λ_ B).hom := by
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, hlu, Category.assoc]
  have hK := hostCap_whiskerLeft_false d ηA ηB mA mB φ hA hφA
  calc _ = (d.adjoint ψ ▷ B) ≫ (((d.adjoint ηA ▷ B) ≫ (λ_ B).hom) ▷ B) ≫ mB ≫ d.adjoint ηB := by
        rw [hF]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (d.adjoint ψ ▷ B) ≫ ((A ⊗ B) ◁ ((λ_ B).inv ≫ (ηA ▷ B))) ≫ twist A B φ ≫ (mA ⊗ₘ mB) ≫
        (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom := by rw [hK]
    _ = (Z ◁ ((λ_ B).inv ≫ (ηA ▷ B))) ≫ (d.adjoint ψ ▷ (A ⊗ B)) ≫ twist A B φ ≫ (mA ⊗ₘ mB) ≫
        (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom := by rw [whisker_exchange_assoc]
    _ = _ := by rw [← hI]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

set_option linter.style.haveILetI false in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A map is the adjoint of its own mate** for self-pairings `X X` and `Y Y` when its adjoint bent through the cap
of `X` is the map bent through the cap of `Y`. -/
theorem mateAdjoint_self_of_cap {X Y : C} (pX : ExactPairing X X) (pY : ExactPairing Y Y) (F : X ⟶ Y)
    (h : (d.adjoint F ▷ X) ≫ pX.evaluation' = (Y ◁ F) ≫ pY.evaluation') : mateAdjoint d pX pY F = F := by
  letI : HasRightDual X := @HasRightDual.mk C _ _ X X pX
  letI : HasRightDual Y := @HasRightDual.mk C _ _ Y Y pY
  have h2 : d.adjoint F = Fᘁ := by
    have h3 : (d.adjoint F ▷ X) ≫ ε_ X (Xᘁ) = ((Fᘁ) ▷ X) ≫ ε_ X (Xᘁ) :=
      h.trans (rightAdjointMate_comp_evaluation F).symm
    have k1 := tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) (d.adjoint F)
    have k2 := tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) (Fᘁ)
    rw [h3] at k1
    exact (cancel_mono _).1 (k1.symm.trans k2)
  unfold mateAdjoint
  change d.adjoint (Fᘁ) = F
  rw [← h2, d.adjoint_adjoint]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The cap form of a cup intertwining**, by the adjoint. -/
theorem cap_intertwine_of_cup {H Z : C} (u : 𝟙_ C ⟶ Z) (m : Z ⊗ Z ⟶ Z) (U : 𝟙_ C ⟶ H) (M : H ⊗ H ⟶ H)
    (χ : H ⟶ Z) (h : u ≫ d.adjoint m ≫ (Z ◁ d.adjoint χ) = U ≫ d.adjoint M ≫ (χ ▷ H)) :
    (Z ◁ χ) ≫ m ≫ d.adjoint u = (d.adjoint χ ▷ H) ≫ M ≫ d.adjoint U := by
  have h2 := congrArg d.adjoint h
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint, Category.assoc] at h2
  exact h2

/-- The adjoint of the unit of a tensor product of two algebras. -/
theorem adjoint_unit_tensor {A B : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) :
    d.adjoint ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) = (d.adjoint a ⊗ₘ d.adjoint b) ≫ (λ_ (𝟙_ C)).hom := by
  rw [d.adjoint_comp, MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, ← d.adjoint_leftUnitor, d.adjoint_adjoint, MonoidalCategory.tensorHom_def']

/-- **The adjoint passage letting a scaled unit through gives the passage letting the adjoint unit through**, for
a nonzero scale. -/
theorem unitL_adjoint_of_scaled {A B : C} (η : 𝟙_ C ⟶ B) (φ : B ⊗ A ⟶ A ⊗ B) {c : ℂ} (hc : c ≠ 0)
    (h : (A ◁ (c • η)) ≫ d.adjoint φ = ((ρ_ A).hom ≫ (λ_ A).inv) ≫ ((c • η) ▷ A)) :
    φ ≫ (A ◁ d.adjoint η) = (d.adjoint η ▷ A) ≫ (λ_ A).hom ≫ (ρ_ A).inv := by
  have h2 := congrArg d.adjoint h
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint, map_smulₛₗ,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    d.adjoint_rightUnitor] at h2
  have hc' : (starRingEnd ℂ) c ≠ 0 := by rwa [map_ne_zero]
  have h3 := smul_right_injective _ hc' h2
  have hl : d.adjoint (λ_ A).inv = (λ_ A).hom := by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  rw [hl] at h3
  simpa only [Category.assoc] using h3

/-- **The Frobenius cap of a twisted host is that of its unscaled product and unit** when the scales of the products
and the units of the two blocks are real and inverse. -/
theorem hostCap_scaled {A B : C} (η₀A : 𝟙_ C ⟶ A) (η₀B : 𝟙_ C ⟶ B) (m₀A : A ⊗ A ⟶ A) (m₀B : B ⊗ B ⟶ B)
    (φ : B ⊗ A ⟶ A ⊗ B) {kA kA' kB kB' : ℂ} (hA : kA * kA' = 1) (hB : kB * kB' = 1)
    (rA : (starRingEnd ℂ) kA' = kA') (rB : (starRingEnd ℂ) kB' = kB') :
    (twist A B φ ≫ (m₀A ⊗ₘ m₀B)) ≫ d.adjoint ((λ_ (𝟙_ C)).inv ≫ (η₀A ⊗ₘ η₀B)) =
      twist A B φ ≫ ((kA • m₀A) ⊗ₘ (kB • m₀B)) ≫ (d.adjoint (kA' • η₀A) ⊗ₘ d.adjoint (kB' • η₀B)) ≫
        (λ_ (𝟙_ C)).hom := by
  have e1 : (kA • m₀A) ⊗ₘ (kB • m₀B) = (kA * kB) • (m₀A ⊗ₘ m₀B) := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
  have e2 : (kA' • d.adjoint η₀A) ⊗ₘ (kB' • d.adjoint η₀B) = (kA' * kB') • (d.adjoint η₀A ⊗ₘ d.adjoint η₀B) := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
  have h1 : kA * kB * (kA' * kB') = 1 := by
    calc kA * kB * (kA' * kB') = (kA * kA') * (kB * kB') := by ring
      _ = 1 := by rw [hA, hB, one_mul]
  have h2 : kA' * kB' * (kA * kB) = 1 := by rw [mul_comm]; exact h1
  rw [adjoint_unit_tensor, map_smulₛₗ, map_smulₛₗ, rA, rB, e1, e2]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, h2, one_smul]

/-- `hostCap_scaled` with the scaled products and units given by equations. -/
theorem hostCap_of_scaled {A B : C} {ηA η₀A : 𝟙_ C ⟶ A} {ηB η₀B : 𝟙_ C ⟶ B} {mA m₀A : A ⊗ A ⟶ A}
    {mB m₀B : B ⊗ B ⟶ B} (φ : B ⊗ A ⟶ A ⊗ B) {kA kA' kB kB' : ℂ} (hmA : mA = kA • m₀A) (hmB : mB = kB • m₀B)
    (hηA : ηA = kA' • η₀A) (hηB : ηB = kB' • η₀B) (hA : kA * kA' = 1) (hB : kB * kB' = 1)
    (rA : (starRingEnd ℂ) kA' = kA') (rB : (starRingEnd ℂ) kB' = kB') :
    twist A B φ ≫ (mA ⊗ₘ mB) ≫ (d.adjoint ηA ⊗ₘ d.adjoint ηB) ≫ (λ_ (𝟙_ C)).hom =
      (twist A B φ ≫ (m₀A ⊗ₘ m₀B)) ≫ d.adjoint ((λ_ (𝟙_ C)).inv ≫ (η₀A ⊗ₘ η₀B)) := by
  subst hmA hmB hηA hηB
  exact (hostCap_scaled d η₀A η₀B m₀A m₀B φ hA hB rA rB).symm

set_option linter.style.haveILetI false in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The adjoint of the mate of a chart through a projection is the chart** (Lemma 15.17): for
self-pairings `X X`, `Y Y`, a self-adjoint idempotent `E` of `X` which is its own mate and whose compression of the cap
of `X` is a cap `c_X`, a map `F` with `E ≫ F = F` whose adjoint bent through `c_X` is `F` bent through the cap of `Y`
is the adjoint of its own mate. -/
theorem mateAdjoint_self_of_projCap {X Y : C} (pX : ExactPairing X X) (pY : ExactPairing Y Y) (F : X ⟶ Y)
    (E : X ⟶ X) (cX : X ⊗ X ⟶ 𝟙_ C) (hFE : E ≫ F = F) (hEa : d.adjoint E = E) (hEE : E ≫ E = E)
    (hEt : (E ▷ X) ≫ pX.evaluation' = (X ◁ E) ≫ pX.evaluation')
    (hcX : (E ▷ X) ≫ (X ◁ E) ≫ pX.evaluation' = cX)
    (hM : (d.adjoint F ▷ X) ≫ cX = (Y ◁ F) ≫ pY.evaluation') : mateAdjoint d pX pY F = F := by
  refine mateAdjoint_self_of_cap d pX pY F ?_
  have hFa : d.adjoint F ≫ E = d.adjoint F := by
    rw [← hEa, ← d.adjoint_comp, hFE]
  have hE : (E ▷ X) ≫ pX.evaluation' = cX := by
    rw [← hcX, ← hEt, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hEE]
  rw [← hM, ← hE, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hFa]

end SymPlGH.Evaluation.Odd.Structure
