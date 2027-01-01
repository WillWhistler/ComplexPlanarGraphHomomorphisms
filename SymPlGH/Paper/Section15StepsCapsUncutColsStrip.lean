module

public import SymPlGH.Paper.Section15StepsCapsUncutHost
public import SymPlGH.Paper.Section15StepsLegCaps
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostRows

/-!
# Section 15.11, Lemma 15.52 ((10h)) for the fine classes of columns: from the strings without lists

The cap of the leg in the middle of `S (b, !b) S'`, uncut, is the cap of the two letters beside the identities of
`S` and `S'` (`capStr`), a map of carriers for both coarse label wires; so it commutes with the two actions of the list
algebra and keeps the strings returning to a place. The passage `c_R` of the fine classes of columns through `T^c` is
the passage `ρ'` through the lists followed by the passage `u'_T` through the string, cut by the place; so the uncut
cap commutes with `c_R` as soon as it commutes with the passages `u'_T` of the strings without lists.

* `capStr`, `capStr_hom`, `uncutCap_eq`: the uncut cap on the strings;
* `uncutCap_returning`: `l(p_c) r(p_c) cap = cap l(p_c) r(p_c)`;
* `Corner.capsUncutCols_of_strip`: `CapsUncutCols` from the strings without lists.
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

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)

/-- **The uncut cap of the two middle letters on the strings**: `S (b, !b) S' → S S'`, the cap of the leg beside the
identities of `S` and `S'`. -/
def capStr (S S' : List Bool) (b : Bool) : Matrix (strType q (S ++ S')) (strType q (S ++ ([b, !b] ++ S'))) ℂ :=
  appendRightMap S (appendLeftMap (S := [b, !b]) (S' := []) S' (legCapVec q : Matrix (strType q []) (strType q [b, !b]) ℂ))

include M in
/-- **The uncut cap is a map of carriers.** -/
theorem capStr_hom (S S' : List Bool) (b : Bool) :
    CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier (S ++ ([b, !b] ++ S'))) ((shoreKindCharts M).strCarrier (S ++ S'))
      (capStr (q := q) S S' b) := by
  have hc : CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier [b, !b]) ((shoreKindCharts M).strCarrier [])
      (legCapVec q : Matrix (strType q []) (strType q [b, !b]) ℂ) := by
    cases b
    · exact legCap_hom M
    · exact legCap'_hom M
  exact appendRightMap_hom (shoreKindCharts M) S _ (appendLeftMap_hom (shoreKindCharts M) S' _ hc)

variable {N : ℕ} (sort : Fin N → Bool)

/-- **The uncut cap with lists adjoined** is the identity of the lists beside the uncut cap of the strings. -/
theorem uncutCap_eq (S S' : List Bool) (b : Bool) :
    uncutCap M sort S S' b =
      (1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ capStr (q := q) S S' b := by
  ext ⟨g, t⟩ ⟨g', x⟩
  simp only [uncutCap, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, capStr, appendRightMap,
    appendLeftMap, Matrix.submatrix_apply, legCapVec]
  by_cases hg : g = g'
  · subst hg
    simp only [if_true, one_mul]
    set u := strAppendEquiv S S' t
    set v := strAppendEquiv S ([b, !b] ++ S') x
    set w := strAppendEquiv [b, !b] S' v.2
    have hu0 : (strAppendEquiv ([] : List Bool) S' u.2) = ((), u.2) := rfl
    rw [hu0]
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    obtain ⟨⟨w1, w2, w3⟩, w4⟩ := w
    simp only [Prod.mk.injEq]
    by_cases h1 : u1 = v1 <;> by_cases h2 : u2 = w4 <;> by_cases h3 : w1 = w2 <;>
      (try erw [Matrix.kroneckerMap_apply]) <;> (try erw [Matrix.of_apply]) <;> simp [h1, h2, h3, Matrix.one_apply]
  · simp [hg]

/-- **The uncut cap keeps the strings returning to a place**: it commutes with both actions of the list algebra. -/
theorem uncutCap_returning (pc : (shoreFamily M).Tup sort → ℂ) (S S' : List Bool) (b : Bool) :
    returning (shoreKindCharts M) sort pc (S ++ S') * uncutCap M sort S S' b =
      uncutCap M sort S S' b * returning (shoreKindCharts M) sort pc (S ++ ([b, !b] ++ S')) := by
  have hl := adjLeft_kron_comm (F := shoreFamily M) sort (capStr (q := q) S S' b) pc
  have hr := adjRight_carrierHom sort _ _ _ (capStr_hom M S S' b) pc
  change adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) pc *
      uncutCap M sort S S' b =
    uncutCap M sort S S' b * (adjLeft (shoreFamily M) sort pc *
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ ([b, !b] ++ S'))) pc)
  rw [uncutCap_eq, Matrix.mul_assoc, ← hr, ← Matrix.mul_assoc, ← hl, Matrix.mul_assoc]

end Shores

section Cols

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
/-- **The uncut caps commute with the passages of the fine classes of columns** once they commute with the passages
`u'_T` of the fine classes of columns through the strings without lists. -/
theorem capsUncutCols_of_strip {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    (hstrip : ∀ (S₁ S₂ : List Bool), S₁ ≠ [] → S₂ ≠ [] → ∀ b : Bool,
      CommutesPass (stripPassC M (S₁ ++ ([b, !b] ++ S₂))) (stripPassC M (S₁ ++ S₂)) (capStr (q := q) S₁ S₂ b)) :
    CapsUncutCols M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T) := by
  intro S₁ S₂ h1 h2 b
  set T₁ := S₁ ++ ([b, !b] ++ S₂) with hT₁
  set T₂ := S₁ ++ S₂ with hT₂
  change colsPass M sort pc T₂ * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ uncutCapAt M sort pc S₁ S₂ b) =
    (uncutCapAt M sort pc S₁ S₂ b ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * colsPass M sort pc T₁
  set R₁ := returning (shoreKindCharts M) sort pc T₁ with hR₁
  set R₂ := returning (shoreKindCharts M) sort pc T₂ with hR₂
  set U := uncutCap M sort S₁ S₂ b with hU
  have hRU : R₂ * U = U * R₁ := uncutCap_returning M sort pc S₁ S₂ b
  have hR₁R₁ : R₁ * R₁ = R₁ := returning_idem' M hpc T₁
  have hf : uncutCapAt M sort pc S₁ S₂ b = U * R₁ := by
    change R₂ * U * R₁ = U * R₁
    rw [hRU, Matrix.mul_assoc, hR₁R₁]
  have hL : CommutesPass (colListPass M sort T₁) (colListPass M sort T₂) U := by
    rw [hU, uncutCap_eq]
    exact CommutesPass.passKron CommutesPass.passOne (hstrip S₁ S₂ h1 h2 b)
  have e1 : colsPass M sort pc T₂ = (R₂ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * colListPass M sort T₂ *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₂) := by
    rw [colsPass, thetaPass, inv_one, one_smul, returning_herm M hpc T₂]
  have e2 : colsPass M sort pc T₁ = (R₁ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * colListPass M sort T₁ *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₁) := by
    rw [colsPass, thetaPass, inv_one, one_smul, returning_herm M hpc T₁]
  rw [hf, e1, e2]
  have k1 : ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₂) *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (U * R₁)) =
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ U) * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₁) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hRU, Matrix.mul_assoc, hR₁R₁]
  have k2 : ((U * R₁) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
      (R₁ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) =
      (R₂ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * (U ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hR₁R₁, hRU]
  calc (R₂ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * colListPass M sort T₂ *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₂) * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (U * R₁))
      = (R₂ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * (colListPass M sort T₂ *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ U)) * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₁) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₂), k1]
        simp only [Matrix.mul_assoc]
    _ = (R₂ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * ((U ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
          colListPass M sort T₁) * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₁) := by rw [hL]
    _ = ((U * R₁) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * ((R₁ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
          colListPass M sort T₁ * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₁)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R₂ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) (U ⊗ₖ _), ← k2]
        simp only [Matrix.mul_assoc]

end Corner

end Cols

end SymPlGH.Paper.Section15Steps
