module

public import SymPlGH.Paper.Section15StepsCapsUncutColsStrip

/-!
# Section 15.11, Lemma 15.52 ((10h)) for the fine classes of rows: from the strings without lists

The passage `c_L` of the fine classes of rows through `T^c` is the passage `ρ` through the lists followed by the
passage `u_T` through the string, cut by the place; the uncut cap of the leg in the middle is the identity of the
lists beside the uncut cap `capStr` of the strings, and it keeps the strings returning to the place. So the uncut cap
commutes with `c_L` as soon as it commutes with the passages `u_T` of the strings without lists.

* `Corner.capsUncutRows_of_strip`: `CapsUncutRows` from the strings without lists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Rows

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

include xfer roots conj keep positive d in
/-- **The uncut caps commute with the passages of the fine classes of rows** once they commute with the passages
`u_T` of the fine classes of rows through the strings without lists. -/
theorem capsUncutRows_of_strip {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    (hstrip : ∀ (S₁ S₂ : List Bool), S₁ ≠ [] → S₂ ≠ [] → ∀ b : Bool,
      CommutesPass (stripPass M (S₁ ++ ([b, !b] ++ S₂))) (stripPass M (S₁ ++ S₂)) (capStr (q := q) S₁ S₂ b)) :
    CapsUncutRows M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T) := by
  intro S₁ S₂ h1 h2 b
  set T₁ := S₁ ++ ([b, !b] ++ S₂) with hT₁
  set T₂ := S₁ ++ S₂ with hT₂
  change rowsPass M sort pc T₂ * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ uncutCapAt M sort pc S₁ S₂ b) =
    (uncutCapAt M sort pc S₁ S₂ b ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * rowsPass M sort pc T₁
  set R₁ := returning (shoreKindCharts M) sort pc T₁ with hR₁
  set R₂ := returning (shoreKindCharts M) sort pc T₂ with hR₂
  set U := uncutCap M sort S₁ S₂ b with hU
  have hRU : R₂ * U = U * R₁ := uncutCap_returning M sort pc S₁ S₂ b
  have hR₁R₁ : R₁ * R₁ = R₁ := returning_idem' M hpc T₁
  have hf : uncutCapAt M sort pc S₁ S₂ b = U * R₁ := by
    change R₂ * U * R₁ = U * R₁
    rw [hRU, Matrix.mul_assoc, hR₁R₁]
  have hL : CommutesPass (rowListPass M sort T₁) (rowListPass M sort T₂) U := by
    rw [hU, uncutCap_eq]
    exact CommutesPass.passKron CommutesPass.passOne (hstrip S₁ S₂ h1 h2 b)
  have e1 : rowsPass M sort pc T₂ = (R₂ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * rowListPass M sort T₂ *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R₂) := by
    rw [rowsPass, thetaPass, inv_one, one_smul, returning_herm M hpc T₂]
  have e2 : rowsPass M sort pc T₁ = (R₁ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * rowListPass M sort T₁ *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R₁) := by
    rw [rowsPass, thetaPass, inv_one, one_smul, returning_herm M hpc T₁]
  rw [hf, e1, e2]
  have k1 : ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R₂) *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (U * R₁)) =
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ U) * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R₁) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hRU, Matrix.mul_assoc, hR₁R₁]
  have k2 : ((U * R₁) ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
      (R₁ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) =
      (R₂ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * (U ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hR₁R₁, hRU]
  calc (R₂ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * rowListPass M sort T₂ *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R₂) * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (U * R₁))
      = (R₂ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * (rowListPass M sort T₂ *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ U)) * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R₁) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R₂), k1]
        simp only [Matrix.mul_assoc]
    _ = (R₂ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * ((U ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          rowListPass M sort T₁) * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R₁) := by rw [hL]
    _ = ((U * R₁) ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * ((R₁ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          rowListPass M sort T₁ * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R₁)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R₂ ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) (U ⊗ₖ _), ← k2]
        simp only [Matrix.mul_assoc]

end Corner

end Rows

end SymPlGH.Paper.Section15Steps
