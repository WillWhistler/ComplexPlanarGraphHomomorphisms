module

public import SymPlGH.Paper.Section15DualLegCornerCode

/-!
# Lemma 15.17(a), `J′`: the pieces of the corner map of a bundle are natural for the coarse codes

The map `W` of rule (L3) for the bundle of `J′` is read through its corner map `w` (the passage of the object through
`(Vᵛ)^c`, read through `ψ^*` and contracted with the cut cup by the evaluation of the leg). Besides the cut passage of
the object (`cutCompAt_code`), its pieces are natural for the coarse codes:

* `dispCompress_unitary`: a unitary passage compressed to a kept range is unitary; so is the passage of a coarse code
  through the object of a bundle (`objCodePass_unitary`);
* `psi_adj_code`: `ψ^*`, from `H ⊗ X` to `X^♮ ⊗ H`;
* `returning_code`: the string `T^c` returning to the place, on `𝒪 ⊗ T`.

Paper: Lemma 15.17(a); Lemma 15.43, (L3); Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Compress

variable {A U L : Type} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U] [Fintype L] [DecidableEq L]

/-- **A unitary passage compressed to a kept range is unitary.** -/
theorem dispCompress_unitary (P : Matrix (A × U) (U × A) ℂ) (i : Matrix A L ℂ) (hi : iᴴ * i = 1)
    (hP : ((i * iᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * P = P * ((1 : Matrix U U ℂ) ⊗ₖ (i * iᴴ)))
    (hu : P * Pᴴ = 1 ∧ Pᴴ * P = 1) :
    SymPlGH.Paper.StepsClassChannelAt.dispCompress P i * (SymPlGH.Paper.StepsClassChannelAt.dispCompress P i)ᴴ = 1 ∧
      (SymPlGH.Paper.StepsClassChannelAt.dispCompress P i)ᴴ * SymPlGH.Paper.StepsClassChannelAt.dispCompress P i = 1 := by
  unfold SymPlGH.Paper.StepsClassChannelAt.dispCompress
  have hP' : Pᴴ * ((i * iᴴ) ⊗ₖ (1 : Matrix U U ℂ)) = ((1 : Matrix U U ℂ) ⊗ₖ (i * iᴴ)) * Pᴴ := by
    have e := congrArg conjTranspose hP
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at e
    exact e
  have k1 : ((1 : Matrix U U ℂ) ⊗ₖ i) * ((1 : Matrix U U ℂ) ⊗ₖ iᴴ) = (1 : Matrix U U ℂ) ⊗ₖ (i * iᴴ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have k2 : (i ⊗ₖ (1 : Matrix U U ℂ)) * (iᴴ ⊗ₖ (1 : Matrix U U ℂ)) = (i * iᴴ) ⊗ₖ (1 : Matrix U U ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have k3 : (iᴴ ⊗ₖ (1 : Matrix U U ℂ)) * ((i * iᴴ) ⊗ₖ (1 : Matrix U U ℂ)) = iᴴ ⊗ₖ (1 : Matrix U U ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hi]; simp
  have k4 : ((1 : Matrix U U ℂ) ⊗ₖ iᴴ) * ((1 : Matrix U U ℂ) ⊗ₖ (i * iᴴ)) = (1 : Matrix U U ℂ) ⊗ₖ iᴴ := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hi]; simp
  have k5 : (iᴴ ⊗ₖ (1 : Matrix U U ℂ)) * (i ⊗ₖ (1 : Matrix U U ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hi, Matrix.one_mul, Matrix.one_kronecker_one]
  have k6 : ((1 : Matrix U U ℂ) ⊗ₖ iᴴ) * ((1 : Matrix U U ℂ) ⊗ₖ i) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hi, Matrix.one_mul, Matrix.one_kronecker_one]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
  constructor
  · calc _ = (iᴴ ⊗ₖ (1 : Matrix U U ℂ)) * (P * ((1 : Matrix U U ℂ) ⊗ₖ (i * iᴴ))) * Pᴴ * (i ⊗ₖ (1 : Matrix U U ℂ)) := by
          rw [← k1]; simp only [Matrix.mul_assoc]
      _ = (iᴴ ⊗ₖ (1 : Matrix U U ℂ)) * ((i * iᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * (P * Pᴴ) * (i ⊗ₖ (1 : Matrix U U ℂ)) := by
          rw [← hP]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [k3, hu.1, Matrix.mul_one, k5]
  · calc _ = ((1 : Matrix U U ℂ) ⊗ₖ iᴴ) * (Pᴴ * ((i * iᴴ) ⊗ₖ (1 : Matrix U U ℂ))) * P * ((1 : Matrix U U ℂ) ⊗ₖ i) := by
          rw [← k2]; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix U U ℂ) ⊗ₖ iᴴ) * ((1 : Matrix U U ℂ) ⊗ₖ (i * iᴴ)) * (Pᴴ * P) * ((1 : Matrix U U ℂ) ⊗ₖ i) := by
          rw [hP']; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [k4, hu.2, Matrix.mul_one, k6]

end Compress

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) (c : Bool)

/-- **The passage of a coarse code through the object of a bundle is unitary.** -/
theorem objCodePass_unitary :
    objCodePass M xfer roots conj keep positive d B c * (objCodePass M xfer roots conj keep positive d B c)ᴴ = 1 ∧
      (objCodePass M xfer roots conj keep positive d B c)ᴴ * objCodePass M xfer roots conj keep positive d B c = 1 :=
  dispCompress_unitary _ _ B.X.iso (coarse_objectComm M xfer roots conj keep positive d bundleSort hpc B.X c)
    ((wordCarrier M d B.X.word).unitary c).symm

/-- **`ψ^*` is natural for the coarse codes**, from `H ⊗ X` to `X^♮ ⊗ H`. -/
theorem psi_adj_code :
    CommutesPass (successiveCarrierPassage ((legHCarrier M bundleSort).pass c)
        (objCodePass M xfer roots conj keep positive d B c))
      (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c)
        ((legHCarrier M bundleSort).pass c))
      B.base.Λ.ψᴴ := by
  have hL := (bundleCodeCarrier M xfer roots conj keep positive d B).unitary c
  have hH := (legHCarrier M bundleSort).unitary c
  have hX := objCodePass_unitary M xfer roots conj keep positive d B c
  have h1 := successiveCarrierPassage_unitary' _ _ ⟨hL.2, hL.1⟩ ⟨hH.2, hH.1⟩
  have h2 := successiveCarrierPassage_unitary' _ _ ⟨hH.2, hH.1⟩ hX
  exact (psi_code M xfer roots conj keep positive d B c).adjoint_of_passUnitary h1.1 h2.2

include hpc in
/-- **The string returning to the place is natural for the coarse codes**, on `𝒪 ⊗ T`. -/
theorem returning_code (T : List Bool) :
    CommutesPass (((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((shoreKindCharts M).strCarrier T)).pass c)
      (((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
        ((shoreKindCharts M).strCarrier T)).pass c)
      (returning (shoreKindCharts M) bundleSort pc T) := by
  have h : CommutesPass (longStrPass (shoreKindCharts M) bundleSort ![c] T)
      (longStrPass (shoreKindCharts M) bundleSort ![c] T) (returning (shoreKindCharts M) bundleSort pc T) :=
    returning_longListPass M bundleSort ![c] hpc T
  rw [longStrPass_one] at h
  exact commutesPass_of_reindexLabel _ h

end SymPlGH.Paper.Section15Steps
