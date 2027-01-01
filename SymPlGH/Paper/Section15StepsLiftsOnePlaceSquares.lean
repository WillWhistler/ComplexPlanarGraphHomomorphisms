module

public import SymPlGH.Paper.Section15StepsLiftsOnePlaceObjects
public import SymPlGH.Paper.Section15StepsLiftsOnePlaceOmegaCancel

/-!
# Section 15.11, Lemma 15.58 (c): from the map rule to the padding of `c_{X,Y}`

For lifts `X^♮`, `Y^♮` at the place `p_c`, a realisation `ρ_Y` of the second and a matrix `σ : X ⊗ Y → Y ⊗ X` with
`c_{X, T⁺} (1 ⊗ F_Y) = (F_Y ⊗ 1) σ`, `F_Y = ρ_Y⁺ I_Y`, the passage `c_{X,Y} = ν⁻¹ (ρ_Y^* ⊗ 1) R_{X,T_Y} (1 ⊗ ρ_Y)`
satisfies, read through the paddings of `X^♮` and the insertion `I_Y`,

  `(1 ⊗ 1 ⊗ ψ_X)(1 ⊗ c_{X,Y} ⊗ 1)(φ_X ⊗ 1 ⊗ 1)(1 ⊗ I_Y) = (I_Y ⊗ 1) σ`.

* `padA3_smul`: the padding is linear.
* `padded_liftCross_eq`: `(ρ_Y⁺^* ⊗ 1) c_{X,T⁺} (1 ⊗ ρ_Y⁺) = ν (1 ⊗ 1 ⊗ ψ_X)(1 ⊗ c_{X,Y} ⊗ 1)(φ_X ⊗ 1 ⊗ 1)`.
* `liftCross_hostIns`: the identity above.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mt Ut Lt Ht : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht]

/-- The padding of a multiple. -/
theorem padA3_smul (c : ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    padA3 (Mt := Mt) (Ht := Ht) (c • Y) = c • padA3 (Mt := Mt) (Ht := Ht) Y := by
  ext a b
  simp only [padA3, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The passage through the padded string, between realised paddings, is the padding of `c_{X,Y}`**:
`(ρ⁺^* ⊗ 1) c_{X,T⁺} (1 ⊗ ρ⁺) = ν (1 ⊗ 1 ⊗ ψ)(1 ⊗ c_{X,Y} ⊗ 1)(φ ⊗ 1 ⊗ 1)`. -/
theorem padded_liftCross_eq (hpc : IsPlace M sort pc) (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) (hν : (ν : ℂ) ≠ 0) :
    ((realPad M sort (realPow n) ρ)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX (realPow n) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ realPad M sort (realPow n) ρ) =
      (ν : ℂ) • (padA2 (Mt := Gm) (Ut := Y₂.Λ.L) Y₁.Λ.ψ *
        padA3 (Mt := Gm) (Ht := Gh) (liftCross Y₁ Y₂ n ρ ν) * padA4 (Ut := Y₂.Λ.L) (Ht := Gh) Y₁.Λ.φ) := by
  have hL := liftStringPass_eq Y₁ (isPlace_legs hpc).1 (realPow n)
  have hc := padTriple_conj (Mt := Gm) (Ht := Gh) (Xo := Xo) Y₁.Λ.ψ Y₁.Λ.φ (Y₁.R (realPow n)) ρᴴ ρ
  have hC : (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) =
      (ν : ℂ) • liftCross Y₁ Y₂ n ρ ν := by
    unfold liftCross
    rw [smul_smul, mul_inv_cancel₀ hν, one_smul]
  rw [hC, padA3_smul, Matrix.mul_smul, Matrix.smul_mul] at hc
  rw [hc, ← hL]
  unfold liftStringPass realPad
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one]
  have k1 : ((((1 : Matrix Gm Gm ℂ) ⊗ₖ ρᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (padConc (shoreKindCharts M) sort (realPow n))ᴴ) ⊗ₖ
      (1 : Matrix Xo Xo ℂ) = ((((1 : Matrix Gm Gm ℂ) ⊗ₖ ρᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        ((padConc (shoreKindCharts M) sort (realPow n))ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have k2 : (1 : Matrix Xo Xo ℂ) ⊗ₖ (padConc (shoreKindCharts M) sort (realPow n) *
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Gh Gh ℂ))) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc (shoreKindCharts M) sort (realPow n)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [k1, k2]
  simp only [Matrix.mul_assoc]

/-- **The passage `c_{X,Y}` read through the paddings and the insertion of the unit of the host** (Lemma 15.58 (c),
proof): from `c_{X, T⁺} (1 ⊗ F_Y) = (F_Y ⊗ 1) σ`,
`(1 ⊗ 1 ⊗ ψ_X)(1 ⊗ c_{X,Y} ⊗ 1)(φ_X ⊗ 1 ⊗ 1)(1 ⊗ I_Y) = (I_Y ⊗ 1) σ`. -/
theorem liftCross_hostIns (hpc : IsPlace M sort pc) (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y₂ n ρ ν)
    (σ : Matrix (Yo × Xo) (Xo × Yo) ℂ)
    (hA : cX (realPow n) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostInsReal Y₂ (realPow n) ρ) =
      (hostInsReal Y₂ (realPow n) ρ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * σ) :
    padA2 (Mt := Gm) (Ut := Y₂.Λ.L) Y₁.Λ.ψ * padA3 (Mt := Gm) (Ht := Gh) (liftCross Y₁ Y₂ n ρ ν) *
        padA4 (Ut := Y₂.Λ.L) (Ht := Gh) Y₁.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostIns Y₂) =
      (hostIns Y₂ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * σ := by
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ.1
  have k := congrArg (fun A => ((realPad M sort (realPow n) ρ)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * A) hA
  simp only at k
  have hfix : (realPad M sort (realPow n) ρ)ᴴ * realPad M sort (realPow n) ρ * hostIns Y₂ = (ν : ℂ) • hostIns Y₂ := by
    rw [realPad_gram hpc Y₂ n ρ ν hρ, Matrix.smul_mul, Matrix.mul_assoc, hostIns_balH, hostIns_balM hpc]
  have hR : ((realPad M sort (realPow n) ρ)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      ((hostInsReal Y₂ (realPow n) ρ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * σ) = (ν : ℂ) • ((hostIns Y₂ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * σ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hostInsReal, ← Matrix.mul_assoc, hfix,
      Matrix.smul_kronecker, Matrix.smul_mul]
  have hL : ((realPad M sort (realPow n) ρ)ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (cX (realPow n) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostInsReal Y₂ (realPow n) ρ)) =
      (ν : ℂ) • (padA2 (Mt := Gm) (Ut := Y₂.Λ.L) Y₁.Λ.ψ * padA3 (Mt := Gm) (Ht := Gh) (liftCross Y₁ Y₂ n ρ ν) *
        padA4 (Ut := Y₂.Λ.L) (Ht := Gh) Y₁.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostIns Y₂)) := by
    rw [hostInsReal, show (1 : Matrix Xo Xo ℂ) ⊗ₖ (realPad M sort (realPow n) ρ * hostIns Y₂) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ realPad M sort (realPow n) ρ) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ hostIns Y₂) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, padded_liftCross_eq hpc Y₁ Y₂ n ρ ν hν, Matrix.smul_mul]
  rw [hL, hR] at k
  exact smul_right_injective _ hν k

end SymPlGH.Paper.Section15Steps
