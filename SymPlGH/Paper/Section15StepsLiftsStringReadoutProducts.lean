module

public import SymPlGH.Paper.Section15StepsLiftsStringReadoutRealisation

/-!
# Section 15.11, Lemma 15.46: the product of two realisations

For realisations `ρ₁`, `ρ₂` of lifts `Y₁`, `Y₂` and the identification `U` of a lift `Y₁₂` of the juxtaposition with
the product of the lifts, `ρ = ε (ρ₁ ⊗ ρ₂) U` carries the two actions and has `ρ^* ρ = ν₁ ν₂`; its range projection
is `ε (E₁ ⊗ E₂) ε^*`, `E_i = ν_i⁻¹ ρ_i ρ_i^*`.

* `strConcatTo_adjoint_mul`: `ε^* ε` is the product over `𝒩`.
* `realisation_product_actions`, `balance_realisations`, `realisation_product_gram`, `realisation_product_range`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M

/-- **`ε^* ε` is the product over `𝒩`**, for a concatenation onto any string. -/
theorem strConcatTo_adjoint_mul (S S' U : List Bool) (h : S ++ S' = U) :
    (strConcatTo Ks sort S S' U h)ᴴ * strConcatTo Ks sort S S' U h =
      balanceWith sort (adjRight Fs sort ((shoreKindCharts M).strCarrier S)) (adjLeft (Y := strType q S') Fs sort) := by
  subst h
  exact strConcat_adjoint_mul_succ Ks sort S S'

variable {S₁ S₂ S₁₂ : List Bool} (h : S₁ ++ S₂ = S₁₂)
  {Xo₁ Xo₂ Xo₁₂ : Type} [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₂] [DecidableEq Xo₂] [Fintype Xo₁₂]
  [DecidableEq Xo₁₂]
  {cX₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁) (Xo₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₂) (Xo₂ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₁₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁₂) (Xo₁₂ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁}
  {Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₂ cX₂}
  {Y₁₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁₂ cX₁₂}
  {j : Matrix (Xo₁ × Xo₂) Xo₁₂ ℂ} {U : Matrix (Y₁.Λ.L × Y₂.Λ.L) Y₁₂.Λ.L ℂ}
  (ρ₁ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q S₁) Y₁.Λ.L ℂ) (ρ₂ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q S₂) Y₂.Λ.L ℂ)

/-- **The product of two realisations carries the two actions.** -/
theorem realisation_product_actions (hU : IsProductLift Y₁ Y₂ Y₁₂ j U)
    (hl₁ : ∀ η, ρ₁ * Y₁.Λ.bim.l η = adjLeft (Y := strType q S₁) Fs sort η * ρ₁)
    (hr₂ : ∀ η, ρ₂ * Y₂.Λ.bim.r η = adjRight Fs sort ((shoreKindCharts M).strCarrier S₂) η * ρ₂) (η : G → ℂ) :
    strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U) * Y₁₂.Λ.bim.l η =
        adjLeft (Y := strType q S₁₂) Fs sort η * (strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U)) ∧
      strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U) * Y₁₂.Λ.bim.r η =
        adjRight Fs sort ((shoreKindCharts M).strCarrier S₁₂) η * (strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U)) := by
  obtain ⟨-, -, hUl, hUr, -⟩ := hU
  constructor
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hUl, ← Matrix.mul_assoc (ρ₁ ⊗ₖ ρ₂), ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hl₁, show (adjLeft (Y := strType q S₁) Fs sort η * ρ₁) ⊗ₖ ρ₂ =
        (adjLeft (Y := strType q S₁) Fs sort η ⊗ₖ (1 : Matrix (G × strType q S₂) (G × strType q S₂) ℂ)) * (ρ₁ ⊗ₖ ρ₂) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, ← Matrix.mul_assoc (strConcatTo _ _ _ _ _ _),
      strConcatTo_adjLeft, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hUr, ← Matrix.mul_assoc (ρ₁ ⊗ₖ ρ₂), ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hr₂, show ρ₁ ⊗ₖ (adjRight Fs sort ((shoreKindCharts M).strCarrier S₂) η * ρ₂) =
        ((1 : Matrix (G × strType q S₁) (G × strType q S₁) ℂ) ⊗ₖ adjRight Fs sort ((shoreKindCharts M).strCarrier S₂) η) * (ρ₁ ⊗ₖ ρ₂) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, ← Matrix.mul_assoc (strConcatTo _ _ _ _ _ _),
      strConcatTo_adjRight, Matrix.mul_assoc]

/-- The product over `𝒩` moves through `ρ₁ ⊗ ρ₂`: `B_S (ρ₁ ⊗ ρ₂) = (ρ₁ ⊗ ρ₂) B_L`. -/
theorem balance_realisations
    (hr₁ : ∀ η, ρ₁ * Y₁.Λ.bim.r η = adjRight Fs sort ((shoreKindCharts M).strCarrier S₁) η * ρ₁)
    (hl₂ : ∀ η, ρ₂ * Y₂.Λ.bim.l η = adjLeft (Y := strType q S₂) Fs sort η * ρ₂) :
    balanceWith sort (adjRight Fs sort ((shoreKindCharts M).strCarrier S₁)) (adjLeft (Y := strType q S₂) Fs sort) * (ρ₁ ⊗ₖ ρ₂) =
      (ρ₁ ⊗ₖ ρ₂) * balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l := by
  simp only [balanceWith, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, hr₁, hl₂]

/-- **The Gram matrix of the product of two realisations**: `ρ^* ρ = ν₁ ν₂`. -/
theorem realisation_product_gram (hU : IsProductLift Y₁ Y₂ Y₁₂ j U) (ν₁ ν₂ : ℝ)
    (hg₁ : ρ₁ᴴ * ρ₁ = (ν₁ : ℂ) • 1) (hg₂ : ρ₂ᴴ * ρ₂ = (ν₂ : ℂ) • 1)
    (hr₁ : ∀ η, ρ₁ * Y₁.Λ.bim.r η = adjRight Fs sort ((shoreKindCharts M).strCarrier S₁) η * ρ₁)
    (hl₂ : ∀ η, ρ₂ * Y₂.Λ.bim.l η = adjLeft (Y := strType q S₂) Fs sort η * ρ₂) :
    (strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U))ᴴ * (strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U)) =
      ((ν₁ * ν₂ : ℝ) : ℂ) • 1 := by
  obtain ⟨hUU, hUb, -⟩ := hU
  have hbU : balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l * U = U := by
    rw [← hUb, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (strConcatTo _ _ _ _ _ _)ᴴ,
    strConcatTo_adjoint_mul, ← Matrix.mul_assoc _ (ρ₁ ⊗ₖ ρ₂), balance_realisations ρ₁ ρ₂ hr₁ hl₂,
    Matrix.mul_assoc (ρ₁ ⊗ₖ ρ₂), hbU, Matrix.conjTranspose_kronecker, Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc (ρ₁ᴴ ⊗ₖ ρ₂ᴴ),
    ← Matrix.mul_kronecker_mul, hg₁, hg₂, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    smul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hUU]
  push_cast
  ring_nf

/-- **The range projection of the product of two realisations**: `(ν₁ ν₂)⁻¹ ρ ρ^* = ε (E₁ ⊗ E₂) ε^*`. -/
theorem realisation_product_range (hU : IsProductLift Y₁ Y₂ Y₁₂ j U) (ν₁ ν₂ : ℝ)
    (hr₁ : ∀ η, ρ₁ * Y₁.Λ.bim.r η = adjRight Fs sort ((shoreKindCharts M).strCarrier S₁) η * ρ₁)
    (hl₂ : ∀ η, ρ₂ * Y₂.Λ.bim.l η = adjLeft (Y := strType q S₂) Fs sort η * ρ₂) :
    (((ν₁ * ν₂ : ℝ) : ℂ)⁻¹) • ((strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U)) *
        (strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U))ᴴ) =
      strConcatTo Ks sort S₁ S₂ S₁₂ h * (((((ν₁ : ℂ)⁻¹) • (ρ₁ * ρ₁ᴴ)) ⊗ₖ (((ν₂ : ℂ)⁻¹) • (ρ₂ * ρ₂ᴴ)))) *
        (strConcatTo Ks sort S₁ S₂ S₁₂ h)ᴴ := by
  obtain ⟨hUU, hUb, -⟩ := hU
  have hεε : strConcatTo Ks sort S₁ S₂ S₁₂ h * balanceWith sort (adjRight Fs sort ((shoreKindCharts M).strCarrier S₁))
      (adjLeft (Y := strType q S₂) Fs sort) = strConcatTo Ks sort S₁ S₂ S₁₂ h := by
    rw [← strConcatTo_adjoint_mul, ← Matrix.mul_assoc, strConcatTo_coisometry, Matrix.one_mul]
  have e : strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U) *
      (strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U))ᴴ =
      strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ * ρ₁ᴴ) ⊗ₖ (ρ₂ * ρ₂ᴴ)) * (strConcatTo Ks sort S₁ S₂ S₁₂ h)ᴴ := by
    calc strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U) *
          (strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * U))ᴴ
        = strConcatTo Ks sort S₁ S₂ S₁₂ h * ((ρ₁ ⊗ₖ ρ₂) * (U * Uᴴ)) * ((ρ₁ ⊗ₖ ρ₂)ᴴ *
            (strConcatTo Ks sort S₁ S₂ S₁₂ h)ᴴ) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = (strConcatTo Ks sort S₁ S₂ S₁₂ h * balanceWith sort (adjRight Fs sort ((shoreKindCharts M).strCarrier S₁))
            (adjLeft (Y := strType q S₂) Fs sort)) * (ρ₁ ⊗ₖ ρ₂) * ((ρ₁ ⊗ₖ ρ₂)ᴴ *
            (strConcatTo Ks sort S₁ S₂ S₁₂ h)ᴴ) := by
          rw [hUb, ← balance_realisations ρ₁ ρ₂ hr₁ hl₂]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hεε, Matrix.conjTranspose_kronecker, Matrix.mul_assoc (strConcatTo _ _ _ _ _ _) (ρ₁ ⊗ₖ ρ₂),
            ← Matrix.mul_assoc (ρ₁ ⊗ₖ ρ₂), ← Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_assoc]
  rw [e, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  push_cast
  ring

end SymPlGH.Paper.Section15Steps
