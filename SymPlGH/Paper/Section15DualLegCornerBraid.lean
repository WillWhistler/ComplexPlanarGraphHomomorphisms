module

public import SymPlGH.Paper.Section15StepsBundlesObjectBraid
public import SymPlGH.Paper.Section15StepsLiftsRuleL3CutPassages

@[expose] public section

/-!
# Lemma 15.17(a), `J′`: the cut passages of an object at every string commute with the further lists

The map `W` of rule (L3) for the bundle of `J′` is built from the cut passage of its object through the string `Vᵛ`
returning to the place, which is not a padded string. The Yang–Baxter relation of the further lists with the strings
of fine classes and with the objects of grade zero (Lemma 15.56) holds at every string of legs:
`stringPassAt_rho_braid` for the passage of a string of fine classes, `cutCompAt_rho_braid` for the cut passage of an
object.

Paper: Lemma 15.17(a); Lemma 15.43, (L3); Lemma 15.56.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Objects

/-! ### The fine classes, strings and objects of grade zero -/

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
  {N Pt : ℕ} (s : Fin N → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

variable {s : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup s → ℂ}

include xfer roots conj keep positive in
/-- **A string of fine classes and the further lists, at any string** (Lemma 15.56): the passage of a string
through `𝒩 ⊗ T`, for every string `T` of legs (not only the padded ones),
commutes with the passages of the further lists, through the string of the fine classes by the passage of its letters,
and through `𝒩 ⊗ T` by `ρ` and then the string. -/
theorem stringPassAt_rho_braid (hpc : IsPlace M s pc) (T : List Bool) (L : List FineLetter) :
    CommutesPass
      (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t)))
      (successiveCarrierPassage
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))
        (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ)
      (stringPass d (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc T)) L) := by
  have hu := longListPass_unitary (shoreFamily M) s t ((shoreKindCharts M).strCarrier T)
  have hs := stringPass_appended M d
    (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t)) hu
    (c' := fun b => successiveCarrierPassage (listRhoPass (shoreFamily M) t (fineCarrier M d b))
      (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc T) b))
    (c := fun b => finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc T) b)
    (fun b => Corner.finePassOf_rho_braid M xfer roots conj keep positive d t hpc T b) L
  rw [stringPass_successive_rho M d t] at hs
  unfold PassBeside at hs
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) t (wordCarrier M d L)
  have hρ1 : (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ * listRhoPass (shoreFamily M) t (wordCarrier M d L) = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact u1
  have hρ2 : listRhoPass (shoreFamily M) t (wordCarrier M d L) * (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact u2
  have hc : CommutesPass
      (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d L))
        (stringPass d (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc T)) L))
      (successiveCarrierPassage
        (stringPass d (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc T)) L)
        (listRhoPass (shoreFamily M) t (wordCarrier M d L)))
      (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
        ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t)) := by
    unfold CommutesPass
    exact hs.symm
  exact commutesPass_of_braid ((probeHalfBraid_of_commutesPass hc).reversed hρ1 hρ2)

include xfer roots conj keep positive in
/-- **The Yang–Baxter relation of the further lists, an object of grade zero and `𝒩 ⊗ T`, at any string** (Lemma 15.56): the
cut passage of an object `X` through `𝒩 ⊗ T`, for every string `T` of legs, commutes with the passages of the further lists, through `X` by
`Φ_X = (objRhoOf X)ᴴ` and through `𝒩 ⊗ T` by `ρ` and then the string:
`(Φ_T then Φ_X) (1 ⊗ c_T) = (c_T ⊗ 1) (Φ_X then Φ_T)`. -/
theorem cutCompAt_rho_braid (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X
      (fun T => Corner.bothSidesFP (N := Pt + N) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
        (isPlace_appended M s t hpc) (padded T))).KeepsAll) (T : List Bool) :
    CommutesPass
      (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t)))
      (successiveCarrierPassage
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))
        (objRhoOf M d X.word X.incl t)ᴴ)
      (cutComp d X.word X.incl (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d s hpc T))
        (returning (shoreKindCharts M) s pc T)) := by
  have hcomm := objRho_comm M d t hpc
    (fun T b => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b) X hk'
  set Q := X.incl * X.inclᴴ with hQ
  set ρL := listRhoPass (shoreFamily M) t (wordCarrier M d X.word)
  have hQh : Qᴴ = Q := by rw [hQ, conjTranspose_mul, conjTranspose_conjTranspose]
  -- the passage of the further lists through the string commutes with the projection onto the object
  have hΦQ : ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ := by
    have e := congrArg Matrix.conjTranspose hcomm
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQh] at e
    exact e
  have hΦX : (objRhoOf M d X.word X.incl t)ᴴ =
      (X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl) := by
    simp only [objRhoOf, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    simp only [ρL, listRhoPass, conjTranspose_conjTranspose]
  have hI : CommutesPass (objRhoOf M d X.word X.incl t)ᴴ ρLᴴ X.incl := by
    unfold CommutesPass
    rw [hΦX]
    calc ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl)
        = ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ Q) *
            ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl) := by
          rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hQ, Matrix.mul_assoc, X.iso, Matrix.mul_one]
      _ = (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
            ((X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ *
              ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl)) := by
          rw [hΦQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
  have hIH : CommutesPass ρLᴴ (objRhoOf M d X.word X.incl t)ᴴ X.inclᴴ := by
    unfold CommutesPass
    rw [hΦX]
    calc (X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ *
          ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl) *
          ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.inclᴴ)
        = (X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
            (ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ Q)) := by
          rw [Matrix.mul_assoc _ _ ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.inclᴴ),
            ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ := by
          rw [hΦQ, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hQ, ← Matrix.mul_assoc, X.iso,
            Matrix.one_mul]
  have hΘ := returning_longListPass M s t hpc T
  have hC := stringPassAt_rho_braid M xfer roots conj keep positive d t hpc T X.word
  have f1 := (CommutesPass.passOne (cX := (objRhoOf M d X.word X.incl t)ᴴ)).passKron hΘ
  have f2 := hI.passKron (CommutesPass.passOne (cX :=
    successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t)))
  have f4 := (CommutesPass.passOne (cX :=
    successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) t))).passKron hIH
  have k := ((f1.passComp f2).passComp hC).passComp f4
  unfold cutComp
  simpa only [Matrix.mul_assoc] using k

end Objects

end SymPlGH.Paper.Section15Steps
