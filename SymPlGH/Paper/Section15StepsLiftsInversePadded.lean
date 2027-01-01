module

public import SymPlGH.Paper.Section15StepsLiftsInverseRange
public import SymPlGH.Paper.Section15StepsLiftsRulesPadding
public import SymPlGH.Paper.Section15StepsLiftsPassingRealisable

/-!
# Section 15.11, Lemma 15.48 ((10d)): the inverse from the padded passages

Let `X` and `Y` be lifted at the places `c` and `c'`, with realisations `ρ_X`, `ρ_Y` and `E = ν_Y⁻¹ ρ_Y ρ_Y^*`.
If the passage of `X^♮` through `T_Y`, cut by `E`, has the same padding at `c` as
`ν_Y⁻¹ (ρ_Y ⊗ 1) c_{Y,X}^* (1 ⊗ ρ_Y^*)`, then, padding being faithful on the maps of a lift,
`R^c_{X,T_Y} (1 ⊗ E) = ν_Y⁻¹ (ρ_Y ⊗ 1) c_{Y,X}^* (1 ⊗ ρ_Y^*)`; compressing by `ρ_Y` gives `c_{X,Y} = c_{Y,X}^*`, and
`c_{Y,X} c_{X,Y} = c_{Y,X} c_{Y,X}^* = 1` on `X^♮ ⊗_𝒩 Y^♮` (15.liftsymm).

* `liftMap_eq_of_padGen_place`: padding is faithful on the maps of a lift at a place.
* `liftCross_adjoint_comm_left`: `c_{Y,X}^*` carries the left action of `X^♮` to that of `Y^♮`.
* `liftCross_inverse_of_padded`: the statement above.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **Padding is faithful on the maps of a lift at a place**: two maps `X^♮ ⊗ (𝒩 ⊗ T) → (𝒩 ⊗ T) ⊗ X^♮` that carry
the left actions, are fixed by the product over `𝒩` and have the same padding agree. -/
theorem liftMap_eq_of_padGen_place (hpc : IsPlace M sort pc)
    (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX) (T : List Bool)
    {Y Y' : Matrix ((G × strType q T) × Λ.L) (Λ.L × (G × strType q T)) ℂ}
    (hYl : ∀ η, Y * (Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ)) =
      (adjLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y)
    (hY'l : ∀ η, Y' * (Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ)) =
      (adjLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y')
    (hYt : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Λ.bim.l * Y = Y)
    (hY't : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Λ.bim.l * Y' = Y')
    (hpad : padGen (padConc (shoreKindCharts M) sort T) Λ.ψ Λ.φ Y =
      padGen (padConc (shoreKindCharts M) sort T) Λ.ψ Λ.φ Y') : Y = Y' := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  have hm := shore_size_ne_zero M
  exact liftMap_eq_of_padGen Λ _ _ (mul_ne_zero hm hm)
    (legM_trace_shore M sort lnum rnum hl hr a b ha hb) (legH_trace_shore M sort lnum rnum hl hr a b ha hb) T
    hYl hY'l hYt hY't hpad

/-- **The adjoint of a passage carries the left actions back**: if `c (l₂(η) ⊗ 1) = (l₁(η) ⊗ 1) c` for all `η`,
then `c^* (l₁(η) ⊗ 1) = (l₂(η) ⊗ 1) c^*`. -/
theorem liftCross_adjoint_comm_left {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    (B₁ : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L₁)
    (B₂ : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L₂)
    (c : Matrix (L₁ × L₂) (L₂ × L₁) ℂ)
    (hc : ∀ η, c * (B₂.l η ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) = (B₁.l η ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) * c) (η : G → ℂ) :
    cᴴ * (B₁.l η ⊗ₖ (1 : Matrix L₂ L₂ ℂ)) = (B₂.l η ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * cᴴ := by
  obtain ⟨η', h, -⟩ := adjLeft_star (Y := Unit) (shoreFamily M) sort η
  have e₁ : (B₁.l η)ᴴ = B₁.l η' := B₁.l_adj η η' h
  have e₂ : (B₂.l η)ᴴ = B₂.l η' := B₂.l_adj η η' h
  have k := congrArg conjTranspose (hc η')
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at k
  have e₁' : (B₁.l η')ᴴ = B₁.l η := by rw [← e₁, conjTranspose_conjTranspose]
  have e₂' : (B₂.l η')ᴴ = B₂.l η := by rw [← e₂, conjTranspose_conjTranspose]
  rw [e₁', e₂'] at k
  exact k.symm

/-- **Lemma 15.48 from the padded passages.** Let `X^♮` (at the place `c`, with (L4)) and `Y^♮` (with (L4)) have
realisations `ρ_X`, `ρ_Y`, and `E = ν_Y⁻¹ ρ_Y ρ_Y^*`. If `R^c_{X,T_Y} (1 ⊗ E)` and
`ν_Y⁻¹ (ρ_Y ⊗ 1) c_{Y,X}^* (1 ⊗ ρ_Y^*)` have the same padding at `c`, then `c_{Y,X} c_{X,Y} = 1` on
`X^♮ ⊗_𝒩 Y^♮`. -/
theorem liftCross_inverse_of_padded (hpc : IsPlace M sort pc) (Y₁ : PlaceLift (pc := pc) Xo cX)
    (Y₂ : PlaceLift (pc := pc') Yo cY) (hL4₂ : rule_L4 Y₂) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y₂ n ρ ν) (m : ℕ)
    (ρX : Matrix (G × strType q (realPow m)) Y₁.Λ.L ℂ) (νX : ℝ) (hρX : IsRealisation Y₁ m ρX νX)
    (hpad : padGen (padConc (shoreKindCharts M) sort (realPow n)) Y₁.Λ.ψ Y₁.Λ.φ
        (Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ((ν : ℂ)⁻¹ • (ρ * ρᴴ)))) =
      padGen (padConc (shoreKindCharts M) sort (realPow n)) Y₁.Λ.ψ Y₁.Λ.φ
        ((ν : ℂ)⁻¹ • ((ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * (liftCross Y₂ Y₁ m ρX νX)ᴴ *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρᴴ)))) :
    liftCross Y₂ Y₁ m ρX νX * liftCross Y₁ Y₂ n ρ ν = balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l := by
  generalize hc : liftCross Y₂ Y₁ m ρX νX = c at hpad
  generalize hE : (ν : ℂ)⁻¹ • (ρ * ρᴴ) = E at hpad
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
  obtain ⟨hcc, hcc', hcl, -⟩ := liftCross_laws Y₂ Y₁ hL4₂ m ρX νX hρX
  rw [hc] at hcc hcc' hcl
  have hR := Y₁.isPass (realPow n)
  -- `ρ^* E = ρ^*` and `E ρ = ρ`
  have hEρ : E * ρ = ρ := by
    rw [← hE, Matrix.smul_mul, Matrix.mul_assoc, hρ.2.1, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hν, one_smul]
  -- the two maps agree
  have key : Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ E) =
      (ν : ℂ)⁻¹ • ((ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * cᴴ * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρᴴ)) := by
    refine liftMap_eq_of_padGen_place hpc Y₁.Λ (realPow n) (fun η => ?_) (fun η => ?_) ?_ ?_ hpad
    · have hk : ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ E) *
          (Y₁.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) =
          (Y₁.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) *
            ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ E) := by
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_assoc, hk, ← Matrix.mul_assoc, hR.2.2.1 η]
      exact Matrix.mul_assoc _ _ _
    · have h1 : ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρᴴ) *
          (Y₁.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q (realPow n)) (G × strType q (realPow n)) ℂ)) =
          (Y₁.Λ.bim.l η ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρᴴ) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_one]
      have h2 := liftCross_adjoint_comm_left (M := M) Y₁.Λ.bim Y₂.Λ.bim c (fun η => (hcl η).1) η
      have h3 : (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * (Y₂.Λ.bim.l η ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) =
          (adjLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (hρ.2.2.1 η).1, Matrix.one_mul]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_assoc _ cᴴ, h2,
        ← Matrix.mul_assoc, h3]
      simp only [Matrix.mul_assoc]
    · have hP : (Y₁.R (realPow n))ᴴ * Y₁.R (realPow n) * ((Y₁.R (realPow n))ᴴ * Y₁.R (realPow n)) =
          (Y₁.R (realPow n))ᴴ * Y₁.R (realPow n) := by
        rw [hR.1]
        exact balanceWith_idem (Y₁.Λ.bim.isRightActionOf) (isLeftActionOf_adjLeft (sort := sort))
      rw [← Matrix.mul_assoc, ← hR.2.1, fixed_of_partialIsometry _ hP]
    · have hb : (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * balanceWith sort Y₂.Λ.bim.r Y₁.Λ.bim.l =
          balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (realPow n))) Y₁.Λ.bim.l *
            (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) :=
        balanceWith_intertwine_left _ _ _ ρ (fun g => (hρ.2.2.1 _).2)
      have hcB : balanceWith sort Y₂.Λ.bim.r Y₁.Λ.bim.l * cᴴ = cᴴ := by
        rw [← hcc, Matrix.mul_assoc]
        have := mul_balance_of_gram cᴴ (c * cᴴ) (by rw [conjTranspose_conjTranspose])
          (by rw [hcc']; exact balanceWith_idem Y₁.Λ.bim.isRightActionOf Y₂.Λ.bim.isLeftActionOf)
        rw [← Matrix.mul_assoc] at this ⊢
        exact this
      rw [Matrix.mul_smul]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc (ρ ⊗ₖ _), hcB]
  -- compress by `ρ`
  have hXY : liftCross Y₁ Y₂ n ρ ν = cᴴ := by
    have k2 : Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) = (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * cᴴ := by
      have e : (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ =
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ E) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEρ]
      rw [e, ← Matrix.mul_assoc, key, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hρ.2.1, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.mul_smul,
        Matrix.mul_one, smul_smul, inv_mul_cancel₀ hν, one_smul]
    simp only [liftCross]
    rw [Matrix.mul_assoc, k2, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hρ.2.1, Matrix.one_mul,
      Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hν, one_smul]
  rw [hXY, hcc']

end SymPlGH.Paper.Section15Steps
