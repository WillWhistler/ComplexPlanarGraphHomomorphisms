module

public import SymPlGH.Evaluation.Odd.Record.CompJBraidSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterReader

/-!
# The pair of the second fused letter read along the source identification (Section 15)

Section 15 (W := F(V), identified with F(V_(R,-1)) through the opening of the source U, and
W^v := F(V^v)), Lemma 15.17 (the bundles have actual half-passages through V and V^v, with the
source identification), Lemma 15.17 (the action on the pair `Y_(ij) = S_i^v ⊗ S_j`).

The letter `l(R, u)` of the right shore is carried at the grade of `−u`, as is the letter of that grade of the left
shore, and the two carriers are identified by the unitary of the grade (`srcMat`): every code of the opened family
passes the right letter as the left letter read along the unitary (`chargedSel_right_block`), the outer codes by the
source identification of the shores (`srcMat_hom`) and the new codes by their half-passages read along the source.
So the pair `[l(R, 1), l(R, −1)]` of the second fused letter is passed as the pair `[l(L, −1), l(L, 1)]` = `Wᵛ W` of
the left shore read along the tensor of the two unitaries (`pairOne_block`, `pairOneFirst_block`,
`pairOneRest_block`). An action whose middle square holds on the left pair gives, read along the unitaries, an action
with the middle square on the pair of the second fused letter (`middle_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Conj

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]

/-- **Successive passages read along unitaries of the two letters** are the successive passage read along their
tensor. -/
theorem successive_block_conj {A A₀ : Matrix (X × D) (D × X) ℂ} {B B₀ : Matrix (Y × D) (D × Y) ℂ}
    (u : Matrix X X ℂ) (v : Matrix Y Y ℂ) (hA : ∀ a b, passageBlock A a b = uᴴ * passageBlock A₀ a b * u)
    (hB : ∀ a b, passageBlock B a b = vᴴ * passageBlock B₀ a b * v) (a c : D) :
    passageBlock (successiveCarrierPassage A B) a c =
      (u ⊗ₖ v)ᴴ * passageBlock (successiveCarrierPassage A₀ B₀) a c * (u ⊗ₖ v) := by
  rw [passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hA, hB, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- A passage is its own reading along the identity. -/
theorem block_conj_one (B : Matrix (Y × D) (D × Y) ℂ) (a b : D) :
    passageBlock B a b = (1 : Matrix Y Y ℂ)ᴴ * passageBlock B a b * 1 := by
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

variable {U V Y₁ Y₂ : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The middle square read along unitaries of the two letters**: an action with the middle square for the passages
`P₀`, `F₀`, `R₀` gives, read along `u₁ ⊗ u₂`, an action with the middle square for the passages read along them. -/
theorem middle_conj {P P₀ : U → U → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ} {F F₀ : U → U → Matrix Y₁ Y₁ ℂ}
    {R R₀ : U → U → Matrix Y₂ Y₂ ℂ} (u₁ : Matrix Y₁ Y₁ ℂ) (u₂ : Matrix Y₂ Y₂ ℂ) (hu₁ : u₁ * u₁ᴴ = 1)
    (hu₂ : u₂ * u₂ᴴ = 1) (hP : ∀ a c, P a c = (u₁ ⊗ₖ u₂)ᴴ * P₀ a c * (u₁ ⊗ₖ u₂))
    (hF : ∀ a b, F a b = u₁ᴴ * F₀ a b * u₁) (hR : ∀ a b, R a b = u₂ᴴ * R₀ a b * u₂)
    (Ct : Matrix (V × U) (U × V) ℂ) (G : V → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hsq : ∀ a c v, P₀ a c * G v = ∑ h₁, ∑ h₂, ∑ v', Ct (v', h₂) (h₁, v) • (G v' * (F₀ h₁ c ⊗ₖ R₀ a h₂)))
    (a c : U) (v : V) :
    P a c * ((u₁ ⊗ₖ u₂)ᴴ * G v * (u₁ ⊗ₖ u₂)) = ∑ h₁, ∑ h₂, ∑ v', Ct (v', h₂) (h₁, v) •
      (((u₁ ⊗ₖ u₂)ᴴ * G v' * (u₁ ⊗ₖ u₂)) * (F h₁ c ⊗ₖ R a h₂)) := by
  have hU : (u₁ ⊗ₖ u₂) * (u₁ ⊗ₖ u₂)ᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu₁, hu₂, one_kronecker_one]
  have hFR : ∀ h₁ h₂, F h₁ c ⊗ₖ R a h₂ = (u₁ ⊗ₖ u₂)ᴴ * (F₀ h₁ c ⊗ₖ R₀ a h₂) * (u₁ ⊗ₖ u₂) := by
    intro h₁ h₂
    rw [hF, hR, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have hL : P a c * ((u₁ ⊗ₖ u₂)ᴴ * G v * (u₁ ⊗ₖ u₂)) = (u₁ ⊗ₖ u₂)ᴴ * (P₀ a c * G v) * (u₁ ⊗ₖ u₂) := by
    rw [hP]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (u₁ ⊗ₖ u₂) (u₁ ⊗ₖ u₂)ᴴ, hU, Matrix.one_mul]
  have hR' : ∀ h₁ h₂ v', ((u₁ ⊗ₖ u₂)ᴴ * G v' * (u₁ ⊗ₖ u₂)) * (F h₁ c ⊗ₖ R a h₂) =
      (u₁ ⊗ₖ u₂)ᴴ * (G v' * (F₀ h₁ c ⊗ₖ R₀ a h₂)) * (u₁ ⊗ₖ u₂) := by
    intro h₁ h₂ v'
    rw [hFR]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (u₁ ⊗ₖ u₂) (u₁ ⊗ₖ u₂)ᴴ, hU, Matrix.one_mul]
  rw [hL, hsq]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hR']

end Conj

section Letters

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {τ : Type} [Fintype τ] [DecidableEq τ]
  {Dt : τ → OpenedCode S} (L : CrossLaws Dt)

/-- The outer carrier of the letter of the left shore at a kept grade is the left carrier of the grade. -/
theorem chargedCarrier_keptLeft (m : Charged.KeptGrade period) :
    chargedCarrier period S.V S.W (Charged.chargeOf period (Charged.keptDLetter period false m)) = S.W m.1 := by
  have h := chargedDCarrier_keptDLetter (S := S) false m
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact h

/-- **A code passes a letter of the right shore as the left letter of its kept grade read along the unitary of the
grade** (for Lemma 15.17): the outer codes by the source identification of the shores, the new codes by their
half-passages read along the source. -/
theorem chargedSel_right_block (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (hr : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) (t : Bool ⊕ (openedNewCodes Dt L).τ)
    (x y : ((openedNewCodes Dt L).family.code t).H) :
    passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
        (Charged.chargeOf period a)).pass t) x y =
      (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period a) ha))ᴴ *
        passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
          (Charged.chargeOf period (Charged.keptDLetter period false
            (Charged.keptGradeOf period (Charged.chargeOf period a) ha)))).pass t) x y *
        srcMat D (Charged.keptGradeOf period (Charged.chargeOf period a) ha) := by
  have ha' := Charged.isKeptD_keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha)
  cases t with
  | inl o =>
    rw [(openedNewCodes Dt L).chargedSel_pass_inl a ha o, (openedNewCodes Dt L).chargedSel_pass_inl _ ha' o,
      chargedSel_toFrob_pass, chargedSel_toFrob_pass]
    rw [show chargedCarrier period S.V S.W (Charged.chargeOf period a) = _ from
        RNatCell.chargedCarrier_right (S := S) _ ha hr,
      chargedCarrier_keptLeft]
    have hom := srcMat_hom (S := S) M (Charged.keptGradeOf period (Charged.chargeOf period a) ha) o x y
    have iso := srcMat_iso M (Charged.keptGradeOf period (Charged.chargeOf period a) ha)
    calc passageBlock ((S.V (Charged.keptGradeOf period (Charged.chargeOf period a) ha).1).pass o) x y
        = ((srcMat D (Charged.keptGradeOf period (Charged.chargeOf period a) ha))ᴴ *
            srcMat D (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) *
            passageBlock ((S.V (Charged.keptGradeOf period (Charged.chargeOf period a) ha).1).pass o) x y := by
          rw [iso, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, ← hom, ← Matrix.mul_assoc]; exact rfl
  | inr s =>
    rw [(openedNewCodes Dt L).chargedSel_pass_inr a ha s, openedNewCodes_passSel Dt L a ha s,
      (openedNewCodes Dt L).chargedSel_pass_inr _ ha' s, openedNewCodes_passSel Dt L _ ha' s,
      Charged.keptSel_keptDLetter]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Charged.keptSel
    simp only [hr, ↓reduceIte]
    exact congrArg (fun T => passageBlock T x y) (hV s _)

/-- The left letter of the grade of `l(R, 1)` has the charge of `l(L, −1)`. -/
theorem chargeOf_partner_one :
    Charged.chargeOf period (Charged.keptDLetter period false (Charged.keptGradeOf period
        (Charged.chargeOf period (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))) =
      Charged.chargeOf period (Charged.dletter period false Degree.negOne) := by
  have hm : (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
      (Charged.isKeptD_one period true)).1 = ((-1 : ZMod period)).val := by
    rw [Charged.keptGradeOf_val, Charged.chargeOf_dletter]
    unfold Charged.letter
    rw [Equiv.apply_symm_apply]
    simp only [↓reduceIte, Charged.grade, Degree.charge_one]
  unfold Charged.keptDLetter
  rw [Charged.chargeOf_dletter period false, Charged.chargeOf_dletter period false]
  congr 1
  apply ZMod.val_injective
  rw [Charged.val_keptDeg, hm, Degree.charge_negOne]

/-- The left letter of the grade of `l(R, −1)` has the charge of `l(L, 1)`. -/
theorem chargeOf_partner_negOne :
    Charged.chargeOf period (Charged.keptDLetter period false (Charged.keptGradeOf period
        (Charged.chargeOf period (Charged.dletter period true Degree.negOne)) (Charged.isKeptD_negOne period true))) =
      Charged.chargeOf period (Charged.dletter period false Degree.one) := by
  have hm : (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true)).1 = ((1 : ZMod period)).val := by
    rw [Charged.keptGradeOf_val, Charged.chargeOf_dletter]
    unfold Charged.letter
    rw [Equiv.apply_symm_apply]
    simp only [↓reduceIte, Charged.grade, Degree.charge_negOne, neg_neg]
  unfold Charged.keptDLetter
  rw [Charged.chargeOf_dletter period false, Charged.chargeOf_dletter period false]
  congr 1
  apply ZMod.val_injective
  rw [Charged.val_keptDeg, hm, Degree.charge_one]

/-- The right letter of degree `d` lies on the right shore. -/
theorem letterEquiv_dletter_true (d : Degree period) :
    (Charged.letterEquiv period (Charged.chargeOf period (Charged.dletter period true d))).1 = true := by
  rw [Charged.chargeOf_dletter]
  unfold Charged.letter
  rw [Equiv.apply_symm_apply]

variable (D) in
/-- **The unitary of the pair of the second fused letter**: the unitaries of the grades of its two letters. -/
abbrev pairOneSrc : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
      (Charged.isKeptD_one period true)) ⊗ₖ
    (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ))

/-- The unitary of the pair of the second fused letter is unitary. -/
theorem pairOneSrc_unitary (M : pair.ShoreMatrices C finite S.charts) :
    pairOneSrc (period := period) D * (pairOneSrc (period := period) D)ᴴ = 1 := by
  unfold pairOneSrc
  rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    srcMat_unitary M, srcMat_unitary M, conjTranspose_one, Matrix.mul_one, one_kronecker_one, one_kronecker_one]

/-- **The left pair `Wᵛ W`**, `[l(L, −1), l(L, 1)]`, as a carrier of the opened family. -/
abbrev pairOneHat : (openedNewCodes Dt L).family.Carrier (Fin q × (Fin q × Unit)) :=
  (chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).tensor
    ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      (Charged.chargeOf period (Charged.dletter period false Degree.one))).tensor
      (FrobCodeFamily.Carrier.unitC (openedNewCodes Dt L).family))

/-- **The first letter of the pair of the second fused letter is `Wᵛ` read along the unitary of its grade.** -/
theorem pairOneFirst_block (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (t : Bool ⊕ (openedNewCodes Dt L).τ)
    (x y : ((openedNewCodes Dt L).family.code t).H) :
    passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass t) x y =
      (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
          (Charged.isKeptD_one period true)))ᴴ *
        passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
          (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass t) x y *
        srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
          (Charged.isKeptD_one period true)) := by
  have h := chargedSel_right_block L M hV _ (Charged.isKeptD_one period true) (letterEquiv_dletter_true Degree.one)
    t x y
  rw [chargeOf_partner_one] at h
  exact h

/-- **The second letter of the pair of the second fused letter is `W` read along the unitary of its grade.** -/
theorem pairOneSecond_block (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (t : Bool ⊕ (openedNewCodes Dt L).τ)
    (x y : ((openedNewCodes Dt L).family.code t).H) :
    passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
        (Charged.chargeOf period (Charged.dletter period true Degree.negOne))).pass t) x y =
      (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
          (Charged.isKeptD_negOne period true)))ᴴ *
        passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
          (Charged.chargeOf period (Charged.dletter period false Degree.one))).pass t) x y *
        srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
          (Charged.isKeptD_negOne period true)) := by
  have h := chargedSel_right_block L M hV _ (Charged.isKeptD_negOne period true)
    (letterEquiv_dletter_true Degree.negOne) t x y
  rw [chargeOf_partner_negOne] at h
  exact h

/-- **The rest of the pair of the second fused letter is the rest of the left pair read along the unitary.** -/
theorem pairOneRest_block (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (t : Bool ⊕ (openedNewCodes Dt L).τ)
    (x y : ((openedNewCodes Dt L).family.code t).H) :
    passageBlock ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass t) x y =
      (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
          (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ *
        passageBlock (((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
          (Charged.chargeOf period (Charged.dletter period false Degree.one))).tensor
          (FrobCodeFamily.Carrier.unitC (openedNewCodes Dt L).family)).pass t) x y *
        (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
          (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) :=
  successive_block_conj _ _ (pairOneSecond_block L M hV t) (block_conj_one _) x y

/-- **The pair of the second fused letter is the left pair `Wᵛ W` read along the unitary of the pair** (Section 15). -/
theorem pairOne_block (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (t : Bool ⊕ (openedNewCodes Dt L).τ)
    (x y : ((openedNewCodes Dt L).family.code t).H) :
    passageBlock (successiveCarrierPassage
        ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass t)
        ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass t)) x y =
      (pairOneSrc (period := period) D)ᴴ * passageBlock ((pairOneHat L).pass t) x y * pairOneSrc (period := period) D :=
  successive_block_conj _ _ (pairOneFirst_block L M hV t) (pairOneRest_block L M hV t) x y

end Letters

end SymPlGH.Evaluation.Odd.Record
