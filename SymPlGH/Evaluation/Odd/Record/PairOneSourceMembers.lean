module

public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedLetterSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Opened.Notation

/-!
# Members in the middle of the pair of the second fused letter read along the source (Lemma 15.17)

Section 15 (`W := F(V)`, identified with `F(V_(R,-1))` through the opening of the source `U`, and
`W^v := F(V^v)`), Lemma 15.17 (the reader and its adjoint are actual), Lemma 13.19.

* `midMat_conj`: the matrix in the middle of a pair of an action read along unitaries `u₁ ⊗ u₂` of the two letters
  is the matrix in the middle of the action, read along `u₁ ⊗ u₂` at the pair and along `u₁`, `u₂` at the letters;
* `chargedWordChart_cons_mem`: a member at a letter beside a member at a word is a member at the word with the
  letter in front;
* `srcCore_letter_mem`: the core of a kept grade is a member from a right letter to the left letter of its charge;
* `pairOneSrc_mid_mem`: **a member in the middle of `Wᵛ W = [l(L, −1), l(L, 1)]`, read along the unitaries of the
  pair of the second fused letter, is a member in the middle of `[l(R, 1), l(R, −1)]`**; the source scales `1 / √q`
  enter four times, as the rational `1 / q²`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker

section MidConj

variable {X Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype Y₁] [Fintype Y₂]

/-- **The matrix in the middle of an action read along unitaries of the two letters**: the matrix in the middle
`(y, ((y₁, x), y₂)) ↦ (G x) y (y₁, y₂)` of the action `x ↦ (u₁ ⊗ u₂)ᴴ (G x) (u₁ ⊗ u₂)` is the matrix in the middle of
`G` read along `u₁ ⊗ u₂` at the pair and along `u₁`, `u₂` at the letters. -/
theorem midMat_conj (G : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (u₁ : Matrix Y₁ Y₁ ℂ) (u₂ : Matrix Y₂ Y₂ ℂ) :
    (Matrix.of fun (y : Y₁ × Y₂) (c : ((Y₁ × Unit) × X) × Y₂) =>
        ((u₁ ⊗ₖ u₂)ᴴ * G c.1.2 * (u₁ ⊗ₖ u₂)) y (c.1.1.1, c.2)) =
      (u₁ ⊗ₖ u₂)ᴴ * (Matrix.of fun (y : Y₁ × Y₂) (c : ((Y₁ × Unit) × X) × Y₂) => G c.1.2 y (c.1.1.1, c.2)) *
        (((u₁ ⊗ₖ (1 : Matrix Unit Unit ℂ)) ⊗ₖ (1 : Matrix X X ℂ)) ⊗ₖ u₂) := by
  ext y ⟨⟨⟨a, ⟨⟩⟩, x⟩, b⟩
  have hM : ∀ c' : ((Y₁ × Unit) × X) × Y₂, ((u₁ ⊗ₖ u₂)ᴴ *
      (Matrix.of fun (y : Y₁ × Y₂) (c : ((Y₁ × Unit) × X) × Y₂) => G c.1.2 y (c.1.1.1, c.2))) y c' =
      ((u₁ ⊗ₖ u₂)ᴴ * G c'.1.2) y (c'.1.1.1, c'.2) := fun _ => rfl
  rw [Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [hM]
  simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, Matrix.kroneckerMap_apply,
    Matrix.one_apply_eq, mul_one, Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single x (fun x' _ hx' => Finset.sum_eq_zero fun _ _ => by simp [hx'])
    (fun h => absurd (Finset.mem_univ x) h)]
  exact Finset.sum_congr rfl fun _ _ => by simp

end MidConj

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp Notation.cw Notation.chL RNatCell.Notation.WI

/-- **A member at a letter beside a member at a word is a member at the word with the letter in front.** -/
theorem chargedWordChart_cons_mem {a b : Fin (Charged.dLetters period)} {X : Matrix (Fin q) (Fin q) ℂ}
    (hX : X ∈ (Lp).currentCodeMapBank (shores (chargedLetterWord D period a)) (shores (chargedLetterWord D period b))
      (currents (chargedLetterWord D period a)) (currents (chargedLetterWord D period b))
      (wordPinChart (chargedLetterWord D period a)) (wordPinChart (chargedLetterWord D period b)))
    {w w' : List (Fin (Charged.dLetters period))} {T : Matrix (WI w') (WI w) ℂ}
    (hT : T ∈ (Lp).currentCodeMapBank (shores (cw w)) (shores (cw w')) (currents (cw w)) (currents (cw w'))
      (chargedWordChart D period w) (chargedWordChart D period w')) :
    X ⊗ₖ T ∈ (Lp).currentCodeMapBank (shores (cw (a :: w))) (shores (cw (b :: w')))
      (currents (cw (a :: w))) (currents (cw (b :: w')))
      (chargedWordChart D period (a :: w)) (chargedWordChart D period (b :: w')) := by
  have hm := (Lp).currentCodeMapBank_parallel hX hT
  refine (Lp).currentCodeMapBank_recastCuts hm rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
  · exact (shores_tensor _ _).symm
  · exact (shores_tensor _ _).symm
  · exact (currents_tensor _ _).symm
  · exact (currents_tensor _ _).symm
  · ext z ⟨y₁, y₂⟩
    rfl
  · ext z ⟨y₁, y₂⟩
    rfl

/-- **The core of a kept grade is a member from a right letter to the left letter of the same charge** (Section 15). -/
theorem srcCore_letter_mem (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {a : Fin (Charged.dLetters period)} (ha : Charged.IsKeptD period a)
    (h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true) {b : Fin (Charged.dLetters period)}
    (hb : Charged.chargeOf period (Charged.keptDLetter period false (Charged.keptGradeOf period
      (Charged.chargeOf period a) ha)) = Charged.chargeOf period b) :
    srcCore D (Charged.keptGradeOf period (Charged.chargeOf period a) ha) ∈ (Lp).currentCodeMapBank
      (shores (chargedLetterWord D period a)) (shores (chargedLetterWord D period b))
      (currents (chargedLetterWord D period a)) (currents (chargedLetterWord D period b))
      (wordPinChart (chargedLetterWord D period a)) (wordPinChart (chargedLetterWord D period b)) := by
  have hB := srcCore_mem D period C conj keep (Charged.keptGradeOf period (Charged.chargeOf period a) ha)
  have hc : chL a = chL (Charged.keptDLetter period true (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) :=
    chargeLetter_congr (chargeOf_right_eq ha h)
  have hc' : chL (Charged.keptDLetter period false (Charged.keptGradeOf period (Charged.chargeOf period a) ha)) =
      chL b := chargeLetter_congr hb
  show srcCore D _ ∈ (Lp).currentCodeMapBank (shores (.letter (chL a) : Word (Letter Lp)))
    (shores (.letter (chL b) : Word (Letter Lp))) (currents (.letter (chL a) : Word (Letter Lp)))
    (currents (.letter (chL b) : Word (Letter Lp))) (wordPinChart (.letter (chL a) : Word (Letter Lp)))
    (wordPinChart (.letter (chL b) : Word (Letter Lp)))
  rw [hc, ← hc']
  exact hB


section Pair

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Xf : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Xf.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Xf.palette.rightOrder}

/-- **A matrix in the middle of the pair `Wᵛ W` that is a member gives, read along the unitaries of the pair of the
second fused letter, a member in the middle of `[l(R, 1), l(R, −1)]`** (Lemma 15.17: the reader and its adjoint
are actual). The source scales `1 / √q` enter four times, as the rational `1 / q²`. -/
theorem pairOneSrc_mid_mem (xfer : FineToLocal D period Xf hl hr) (C : FramedCyclicPresentation D period)
    (positive : 0 < q) (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {w : List (Fin (Charged.dLetters period))}
    {M₀ : Matrix (WI [Charged.dletter period false Degree.negOne, Charged.dletter period false Degree.one])
      ((WI [Charged.dletter period false Degree.negOne] × openedIdx S w) ×
        WI [Charged.dletter period false Degree.one]) ℂ}
    (hM₀ : M₀ ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (cw [Charged.dletter period false Degree.negOne]))
        (shores (openedKeptWord D period w))) (shores (cw [Charged.dletter period false Degree.one])))
      (shores (cw [Charged.dletter period false Degree.negOne, Charged.dletter period false Degree.one]))
      (Fin.append (Fin.append (currents (cw [Charged.dletter period false Degree.negOne]))
        (currents (openedKeptWord D period w))) (currents (cw [Charged.dletter period false Degree.one])))
      (currents (cw [Charged.dletter period false Degree.negOne, Charged.dletter period false Degree.one]))
      (orderedProductChart (orderedProductChart (chargedWordChart D period [Charged.dletter period false Degree.negOne])
        (openedKeptChart S w)) (chargedWordChart D period [Charged.dletter period false Degree.one]))
      (chargedWordChart D period
        [Charged.dletter period false Degree.negOne, Charged.dletter period false Degree.one])) :
    (pairOneSrc (period := period) D)ᴴ * M₀ *
      (((srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
          (Charged.isKeptD_one period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) ⊗ₖ
          (1 : Matrix (openedIdx S w) (openedIdx S w) ℂ)) ⊗ₖ
        (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
          (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ))) ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (cw [Charged.dletter period true Degree.one]))
        (shores (openedKeptWord D period w))) (shores (cw [Charged.dletter period true Degree.negOne])))
      (shores (cw [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]))
      (Fin.append (Fin.append (currents (cw [Charged.dletter period true Degree.one]))
        (currents (openedKeptWord D period w))) (currents (cw [Charged.dletter period true Degree.negOne])))
      (currents (cw [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]))
      (orderedProductChart (orderedProductChart (chargedWordChart D period [Charged.dletter period true Degree.one])
        (openedKeptChart S w)) (chargedWordChart D period [Charged.dletter period true Degree.negOne]))
      (chargedWordChart D period
        [Charged.dletter period true Degree.one, Charged.dletter period true Degree.negOne]) := by
  have hA := srcCore_letter_mem C conj keep (Charged.isKeptD_one period true) (letterEquiv_dletter_true Degree.one)
    chargeOf_partner_one
  have hB := srcCore_letter_mem C conj keep (Charged.isKeptD_negOne period true)
    (letterEquiv_dletter_true Degree.negOne) chargeOf_partner_negOne
  have e₀ := chargedWordChart_wire C positive []
  have inA := chargedWordChart_cons_mem hA e₀
  have inB := chargedWordChart_cons_mem hB e₀
  have hIn := (Lp).currentCodeMapBank_parallel ((Lp).currentCodeMapBank_parallel inA
    (opened_wire (S := S) xfer (chargedWordChart_wire C positive w))) inB
  have hOut := chargedWordChart_cons_mem (local_adjoint C conj keep hA)
    (chargedWordChart_cons_mem (local_adjoint C conj keep hB) e₀)
  have s₁ := (Lp).currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (orderedProductChart_isometry _ _ (chargedWordChart_iso _) (openedKeptChart_iso S _)) (chargedWordChart_iso _)))
    hIn hM₀
  have s₂ := (Lp).currentCodeMapBank_series (chart_iso_classical (chargedWordChart_iso _)) s₁ hOut
  have hq : (q : D.presentation.field.K) ≠ 0 := by
    intro h0
    have h1 := congrArg D.presentation.field.complexEmbedding h0
    rw [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.mpr positive.ne') h1
  have s₃ := currentCodeMapBank_read_smul (mul_ne_zero (inv_ne_zero hq) (inv_ne_zero hq)) s₂
  convert s₃ using 1
  rw [map_mul, map_inv₀, map_natCast]
  simp only [pairOneSrc, srcMat_eq_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have hs : hadamardClassScale (Fin q) * hadamardClassScale (Fin q) = (q : ℂ)⁻¹ := by
    rw [hadamardClassScale_mul_self, Fintype.card_fin]
  simp only [star_mul', hadamardClassScale_adjoint]
  rw [← hs]

end Pair

end SymPlGH.Evaluation.Odd.Record
