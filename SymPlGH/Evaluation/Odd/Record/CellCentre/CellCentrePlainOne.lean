module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNatural
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Record.CompJPlaceAction
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.LandColumnReadings

/-!
# The plain first marginal on the second fused letter is the first read along the pair unitary (Section 15)

Lemma 15.17 (the plain first marginal), Section 15 (the second fused letter is
read along the unitaries of the grades of its two letters), Lemma 15.17.

Write `P = U₁ ⊗ (U₂ ⊗ 1)` for the unitary of the pair of the second fused letter. When the action of the centre on the
head letter of the right shore is `U₁ᴴ A₀ U₁` (`centreHeadAct`), the slices of its host action are `Pᴴ σ⁰_z P`
(`centreHostSlice_one`). When the action of the points of a comparison code on the second pair is `Pᴴ Act₀ P`
(`cellLegsAct_one_eq`), its slices are `Pᴴ Θ⁰_h P`, `Θ⁰` the passed partition of `Act₀` through the first letter of
the first pair (`pointSlice_one`, from `pairOneFirst_block`). Hence a plain marginal `σ⁰_z = Σ_h f(h) Θ⁰_h` on the
first letter gives the plain marginal `σ¹_z = Σ_h f(h) Θ¹_h` on the second (`plain_one_of_conj`, `centrePlain_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open scoped Kronecker

section Generic

variable {H : Type} [Fintype H]

/-- **A plain combination read along a unitary**: if `σ¹ = Pᴴ σ⁰ P`, `Θ¹_h = Pᴴ Θ⁰_h P` and `σ⁰ = Σ_h f(h) Θ⁰_h`, then
`σ¹ = Σ_h f(h) Θ¹_h`. -/
theorem plain_one_of_conj {W : Type} [Fintype W] (P σ₀ σ₁ : Matrix W W ℂ) (Θ₀ Θ₁ : H → Matrix W W ℂ) (f : H → ℂ)
    (hσ : σ₁ = Pᴴ * σ₀ * P) (hΘ : ∀ h, Θ₁ h = Pᴴ * Θ₀ h * P) (h₀ : σ₀ = ∑ h, f h • Θ₀ h) :
    σ₁ = ∑ h, f h • Θ₁ h := by
  rw [hσ, h₀]
  simp only [hΘ, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- The second letter of the pair of the second fused letter is read along a unitary. -/
theorem pairOneSnd_unitary (M : pair.ShoreMatrices C finite S.charts) :
    (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
        (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ *
      (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
        (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) = 1 := by
  have hu : srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true)) * (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period
        (Charged.dletter period true Degree.negOne)) (Charged.isKeptD_negOne period true)))ᴴ = 1 :=
    srcMat_unitary M _
  have hu' := mul_eq_one_comm.1 hu
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu', conjTranspose_one, Matrix.mul_one, one_kronecker_one]

/-- **The host slices of the centre on the second fused letter** (Lemma 15.17): for an action whose head action
on `l(R, 1)` is that on `l(L, −1)` read along the unitary `U₁` of its grade, `σ¹_z = Pᴴ σ⁰_z P`. -/
theorem centreHostSlice_one (M : pair.ShoreMatrices C finite S.charts)
    (Az : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (hA : Az 1 = conjAct (RNatCell.rightHeadSrc (D := D) (period := period)) (Az 0))
    (z : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H) :
    placeSlice (ResolvedChargedData.centreHostAction Dt L Az 1) z =
      (pairOneSrc (period := period) D)ᴴ * placeSlice (ResolvedChargedData.centreHostAction Dt L Az 0) z *
        pairOneSrc (period := period) D := by
  rw [ResolvedChargedData.placeSlice_centreHostAction, ResolvedChargedData.placeSlice_centreHostAction, hA]
  have e : openedVec (K := (openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)) (Dt RNatSort.centre).emb
      (conjAct (RNatCell.rightHeadSrc (D := D) (period := period)) (Az 0)) z =
      (RNatCell.rightHeadSrc (D := D) (period := period))ᴴ *
        openedVec (K := (openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)) (Dt RNatSort.centre).emb
          (Az 0) z * RNatCell.rightHeadSrc (D := D) (period := period) :=
    sum_smul_conjAct _ _ _
  rw [e]
  exact conj_kron_one _ _ _ (pairOneSnd_unitary M)

/-- **The point slices of a comparison code on the second fused letter** (for Lemma 15.17): for an action on the
second pair that is `Pᴴ Act₀ P`, the slice at `h` is `Pᴴ Θ⁰_h P` with `Θ⁰_h = Σ_l Q⁰_l (S_(l, h) ⊗ 1)` the passed
partition of `Act₀` through the first letter of the first pair. -/
theorem pointSlice_one (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (Act₀ : openedIdx S (Dt (RNatSort.comp 1)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hAct : ∀ x, Act 1 x = (pairOneSrc (period := period) D)ᴴ * Act₀ x * pairOneSrc (period := period) D)
    (h : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).H) :
    placeSlice (openedPointAction Dt L Act 1) h =
      (pairOneSrc (period := period) D)ᴴ *
        refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
          (Sum.inr (RNatSort.comp 1))) id (middleAction (Dt (RNatSort.comp 1)).emb Act₀) h *
        pairOneSrc (period := period) D := by
  have hU2 := pairOneSnd_unitary M
  have hPP : pairOneSrc (period := period) D * (pairOneSrc (period := period) D)ᴴ = 1 := pairOneSrc_unitary M
  have hmid : ∀ l, middleAction (Dt (RNatSort.comp 1)).emb (Act 1) l =
      (pairOneSrc (period := period) D)ᴴ * middleAction (Dt (RNatSort.comp 1)).emb Act₀ l *
        pairOneSrc (period := period) D := by
    intro l
    unfold middleAction
    simp only [hAct, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hblk : ∀ l, passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
      (Sum.inr (RNatSort.comp 1))) l h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      (pairOneSrc (period := period) D)ᴴ *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
          (Sum.inr (RNatSort.comp 1))) l h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        pairOneSrc (period := period) D := by
    intro l
    rw [pairOneFirst_block L M hV (Sum.inr (RNatSort.comp 1)) l h]
    exact conj_kron_one _ _ _ hU2
  show refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
      (Sum.inr (RNatSort.comp 1))) id (middleAction (Dt (RNatSort.comp 1)).emb (Act 1)) h = _
  unfold refPassedPartition
  simp only [hblk, Finset.mul_sum, Finset.sum_mul, id]
  refine Finset.sum_congr rfl fun l _ => ?_
  erw [hmid l]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pairOneSrc (period := period) D) (pairOneSrc (period := period) D)ᴴ, hPP,
    Matrix.one_mul]
  rfl

/-- **The plain first marginal on the second fused letter** (Lemma 15.17): when the centre acts on
`l(R, 1)` along `U₁` and the points on the second pair along `P = U₁ ⊗ (U₂ ⊗ 1)`, a plain marginal
`σ⁰_z = Σ_h f(h) Θ⁰_h` through the first pair gives `σ¹_z = Σ_h f(h) Θ¹_h`. -/
theorem centrePlain_one (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (Az : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (hA : Az 1 = conjAct (RNatCell.rightHeadSrc (D := D) (period := period)) (Az 0))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (Act₀ : openedIdx S (Dt (RNatSort.comp 1)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hAct : ∀ x, Act 1 x = (pairOneSrc (period := period) D)ᴴ * Act₀ x * pairOneSrc (period := period) D)
    (z : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H)
    (f : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).H → ℂ)
    (h₀ : placeSlice (ResolvedChargedData.centreHostAction Dt L Az 0) z = ∑ h, f h •
      refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inr (RNatSort.comp 1))) id (middleAction (Dt (RNatSort.comp 1)).emb Act₀) h) :
    placeSlice (ResolvedChargedData.centreHostAction Dt L Az 1) z =
      ∑ h, f h • placeSlice (openedPointAction Dt L Act 1) h :=
  plain_one_of_conj _ _ _ _ _ f (centreHostSlice_one L M Az hA z) (pointSlice_one L M hV Act Act₀ hAct) h₀

end SymPlGH.Evaluation.Odd.Record
