module

public import SymPlGH.Paper.Section15StepsLiftsCrossLaws

/-!
# Section 15.11, Lemma 15.48 ((10d)): the reduction to the part of grade zero of a string

The proof of (15.liftsymm) first reduces to an object `Y` that is the part of grade zero of a string. Let `Y'`
be the range of a projection `π` on `Y`, with the lift `ι^♮` of the inclusion, `ι^{♮*} ι^♮ = 1`, a map of
bimodules that commutes with the passages through every string, and the realisation `ρ_{Y'} = ρ_Y ι^♮` with
`ν_{Y'} = ν_Y`. Then `c_{X,Y'} = (ι^{♮*} ⊗ 1) c_{X,Y} (1 ⊗ ι^♮)`, `c_{Y',X} = (1 ⊗ ι^{♮*}) c_{Y,X} (ι^♮ ⊗ 1)`,
and `c_{X,Y}` commutes with `π^♮ = ι^♮ ι^{♮*}` by (15.relrule); so `c_{Y,X} c_{X,Y} = 1` gives
`c_{Y',X} c_{X,Y'} = 1`.

* `liftCross_realisation_right`: `c_{X,Y'} = (ι^{♮*} ⊗ 1) c_{X,Y} (1 ⊗ ι^♮)` for `ρ_{Y'} = ρ_Y ι^♮`.
* `liftCross_realisation_left`: `c_{Y',X} = (1 ⊗ ι^{♮*}) c_{Y,X} (ι^♮ ⊗ 1)`.
* `liftCross_range_commute`: `c_{X,Y} (1 ⊗ π^♮) = (π^♮ ⊗ 1) c_{X,Y}`.
* `balanceWith_isometry_right`: the product over `𝒩` compressed by an isometry of bimodules.
* `liftCross_inverse_of_range`: the reduction.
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
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo Yo' : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Yo] [DecidableEq Yo] [Fintype Yo'] [DecidableEq Yo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo')
    (Yo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The passage through a range, by the realisation `ρ_Y ι^♮`**: `c_{X,Y'} = (ι^{♮*} ⊗ 1) c_{X,Y} (1 ⊗ ι^♮)`. -/
theorem liftCross_realisation_right (Y₁ : PlaceLift (pc := pc) Xo cX) (Y : PlaceLift (pc := pc') Yo cY)
    (Y' : PlaceLift (pc := pc') Yo' cY') (il : Matrix Y.Λ.L Y'.Λ.L ℂ) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) :
    liftCross Y₁ Y' n (ρ * il) ν =
      (ilᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * liftCross Y₁ Y n ρ ν * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ il) := by
  simp only [liftCross, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.conjTranspose_mul,
    show (ilᴴ * ρᴴ) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) =
      (ilᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    show (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (ρ * il) =
      ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ il) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]

/-- **The passage of a range through a lift**: for the lift `ι^♮` of the inclusion, an isometry commuting with
the passages through every string, `c_{Y',X} = (1 ⊗ ι^{♮*}) c_{Y,X} (ι^♮ ⊗ 1)`. -/
theorem liftCross_realisation_left (Y₁ : PlaceLift (pc := pc) Xo cX) (Y : PlaceLift (pc := pc') Yo cY)
    (Y' : PlaceLift (pc := pc') Yo' cY') (il : Matrix Y.Λ.L Y'.Λ.L ℂ) (hil : ilᴴ * il = 1)
    (hcomm : ∀ T, Y.R T * (il ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ il) * Y'.R T)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₁.Λ.L ℂ) (ν : ℝ) :
    liftCross Y' Y₁ n ρ ν =
      ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ilᴴ) * liftCross Y Y₁ n ρ ν * (il ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) := by
  rw [Matrix.mul_assoc, liftCross_natural_left Y' Y Y₁ il hcomm n ρ ν, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hil, Matrix.one_kronecker_one, Matrix.one_mul]

/-- **The passage commutes with the lift of the projection onto a range** (15.relrule): for realisations `ρ`
of `Y` and `ρ ι^♮` of the range, with `ρ^* ρ = ν`, `c_{X,Y} (1 ⊗ ι^♮ ι^{♮*}) = (ι^♮ ι^{♮*} ⊗ 1) c_{X,Y}`. -/
theorem liftCross_range_commute (Y₁ : PlaceLift (pc := pc) Xo cX) (Y : PlaceLift (pc := pc') Yo cY)
    (Y' : PlaceLift (pc := pc') Yo' cY') (hL4 : rule_L4 Y₁) (il : Matrix Y.Λ.L Y'.Λ.L ℂ) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : ρᴴ * ρ = (ν : ℂ) • 1)
    (hρ' : IsRealisation Y' n (ρ * il) ν) :
    liftCross Y₁ Y n ρ ν * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (il * ilᴴ)) =
      ((il * ilᴴ) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * liftCross Y₁ Y n ρ ν := by
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ'.1)
  have hrel := relRule_realisation hL4 hρ'
  set E := (ν : ℂ)⁻¹ • ((ρ * il) * (ρ * il)ᴴ) with hE
  have h1 : ρ * (il * ilᴴ) = E * ρ := by
    rw [hE, Matrix.smul_mul, Matrix.conjTranspose_mul]
    rw [show ρ * il * (ilᴴ * ρᴴ) * ρ = ρ * il * ilᴴ * (ρᴴ * ρ) by simp only [Matrix.mul_assoc], hρ,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hν, one_smul, Matrix.mul_assoc]
  have h2 : ρᴴ * E = (il * ilᴴ) * ρᴴ := by
    rw [hE, Matrix.mul_smul, Matrix.conjTranspose_mul]
    rw [show ρᴴ * (ρ * il * (ilᴴ * ρᴴ)) = (ρᴴ * ρ) * (il * ilᴴ) * ρᴴ by simp only [Matrix.mul_assoc], hρ,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hν, one_smul]
  simp only [liftCross, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1,
    show (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (E * ρ) =
      ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ E) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (Y₁.R (realPow n)), hrel, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, h2,
    show ((il * ilᴴ) * ρᴴ) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) =
      ((il * ilᴴ) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * (ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  simp only [Matrix.mul_assoc]

/-- **The product over `𝒩` compressed by an isometry of bimodules**: for `ι` with `ι^* ι = 1` carrying the left
action of `Y'` to that of `Y`, `(1 ⊗ ι^*) (r ⊗_𝒩 l_Y) (1 ⊗ ι) = r ⊗_𝒩 l_{Y'}`. -/
theorem balanceWith_isometry_right {L₁ L L' : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L] [DecidableEq L]
    [Fintype L'] [DecidableEq L'] (r : (G → ℂ) → Matrix L₁ L₁ ℂ) (l : (G → ℂ) → Matrix L L ℂ)
    (l' : (G → ℂ) → Matrix L' L' ℂ) (il : Matrix L L' ℂ) (hil : ilᴴ * il = 1) (hint : ∀ η, il * l' η = l η * il) :
    ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ilᴴ) * balanceWith sort r l * ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ il) =
      balanceWith sort r l' := by
  have h := balanceWith_compress_right (sort := sort) r l l' il 1 (fun g => by
    rw [Matrix.mul_assoc, ← hint, ← Matrix.mul_assoc, hil, Matrix.one_mul, one_smul])
  rwa [one_smul] at h

/-- **Lemma 15.48, the reduction to the part of grade zero of a string.** Let `Y'` be a lift whose realisation is
`ρ ι^♮` for a realisation `ρ` of `Y` (`ρ^* ρ = ν`) and the lift `ι^♮` of an inclusion: an isometry of bimodules
that commutes with the passages through every string. If `c_{Y,X} c_{X,Y} = 1` on `X^♮ ⊗_𝒩 Y^♮`, then
`c_{Y',X} c_{X,Y'} = 1` on `X^♮ ⊗_𝒩 Y'^♮`. -/
theorem liftCross_inverse_of_range (Y₁ : PlaceLift (pc := pc) Xo cX) (Y : PlaceLift (pc := pc') Yo cY)
    (Y' : PlaceLift (pc := pc') Yo' cY') (hL4 : rule_L4 Y₁) (il : Matrix Y.Λ.L Y'.Λ.L ℂ) (hil : ilᴴ * il = 1)
    (hbim : BimodHom sort Y'.Λ.bim Y.Λ.bim il)
    (hcomm : ∀ T, Y.R T * (il ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ il) * Y'.R T)
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : ρᴴ * ρ = (ν : ℂ) • 1)
    (hρ' : IsRealisation Y' n (ρ * il) ν) (m : ℕ) (ρX : Matrix (G × strType q (realPow m)) Y₁.Λ.L ℂ) (νX : ℝ)
    (hsym : liftCross Y Y₁ m ρX νX * liftCross Y₁ Y n ρ ν = balanceWith sort Y₁.Λ.bim.r Y.Λ.bim.l) :
    liftCross Y' Y₁ m ρX νX * liftCross Y₁ Y' n (ρ * il) ν = balanceWith sort Y₁.Λ.bim.r Y'.Λ.bim.l := by
  rw [liftCross_realisation_left Y₁ Y Y' il hil hcomm, liftCross_realisation_right Y₁ Y Y' il]
  have hπil : il * ilᴴ * il = il := by rw [Matrix.mul_assoc, hil, Matrix.mul_one]
  calc ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ilᴴ) * liftCross Y Y₁ m ρX νX * (il ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) *
        ((ilᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * liftCross Y₁ Y n ρ ν * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ il))
      = ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ilᴴ) * liftCross Y Y₁ m ρX νX *
          (((il * ilᴴ) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * liftCross Y₁ Y n ρ ν) *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ il) := by
        rw [show (il * ilᴴ) ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) =
            (il ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * (ilᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ilᴴ) * (liftCross Y Y₁ m ρX νX * liftCross Y₁ Y n ρ ν) *
          ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (il * ilᴴ * il)) := by
        rw [← liftCross_range_commute Y₁ Y Y' hL4 il n ρ ν hρ hρ',
          show (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (il * ilᴴ * il) =
            ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ (il * ilᴴ)) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ il) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
    _ = balanceWith sort Y₁.Λ.bim.r Y'.Λ.bim.l := by
        rw [hsym, hπil]
        exact balanceWith_isometry_right (M := M) (sort := sort) Y₁.Λ.bim.r Y.Λ.bim.l Y'.Λ.bim.l il hil
          (fun η => (hbim η).1)

end SymPlGH.Paper.Section15Steps
