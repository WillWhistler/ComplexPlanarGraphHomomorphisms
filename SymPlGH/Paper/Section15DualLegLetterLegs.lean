module

public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutRealisable
public import SymPlGH.Paper.Section15DualLegLetterHom
public import SymPlGH.Paper.Section15DualLegShoreCharts

/-!
# Lemma 15.17(a), the dual leg: the action `ȷ′` of a fine letter on the string `Vᵛ V` is realisable

At the charts `K′ = dualLegCharts M` the string of the letters `[true, false]` is `Vᵛ V`. The action `ȷ′` of a fine
letter is the transpose of `ȷ` (`classLegK'`): for a fine class `φ` of rows, the inclusion of the fine wire into the
leg `A = L_0`, followed by the copying `A → Vᵛ ⊗ V`, the adjoint of the coordinate product of the letters of the
grades `-1` and `1`; for a fine class `ψ` of columns, the inclusion into the right letter of grade zero, the copying
into the right letters of the grades `-1` and `1`, and the source turns `H̄` and `H` onto `Vᵛ` and `V`.

* `leftCup_realisableK'`, `rightCup_realisableK'`: the copyings `L_0 → Vᵛ ⊗ V` and `R_0 → R_{-1} ⊗ R_1`;
* `turnPair_realisableK'`: `H̄ ⊗ H : R_{-1} ⊗ R_1 → Vᵛ ⊗ V`;
* `pairToStr_realisableK'`: the pair of legs `Vᵛ ⊗ V` is the string `Vᵛ V`;
* `jmathLegK'`, `jmathLegK'_false`: `ȷ′` on the legs, and `ȷ′ = ȷ` at the rows;
* `jmathLeg_realisableK'`: `ȷ′` on the legs, from the fine wire of either side to the string `Vᵛ V`.

Paper: Lemma 15.17(a); Lemma 15.46.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open WordChart SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (d : FineCodeData M.X S.charts.right S.charts.left)

local notation "LP" => FramedCyclicPresentation.localPalette D period

include conj keep in
/-- **The copying `L_0 → Vᵛ ⊗ V`, `e_x ↦ e_x ⊗ ē_x`, is realisable**: the adjoint of the coordinate product of the
letters of the grades `-1` and `1`. -/
theorem leftCup_realisableK' (positive : 0 < q) :
    (pinWord D period false).Realisable (((dualLegCharts M).legWord true).tensor ((dualLegCharts M).legWord false))
      (coordinateCopy (C := Fin q)) := by
  have hp : (period - 1) + 1 = period := by
    have := Nat.pos_of_ne_zero (NeZero.ne period); omega
  have h := leftCopy_mem D period C positive (period - 1) 1 period hp
  have h' := local_adjoint C conj keep h
  rw [Matrix.conjTranspose_conjTranspose, currents_leftWord_period] at h'
  exact h'

include conj keep in
/-- **The copying `R_0 → R_{-1} ⊗ R_1`, `e_z ↦ e_z ⊗ ē_z`, is realisable.** -/
theorem rightCup_realisableK' (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    (pinWord D period true).Realisable ((rightLetterWord D period (period - 1)).tensor (rightLetterWord D period 1))
      (coordinateCopy (C := Fin q)) := by
  have hp : (period - 1) + 1 = period := by
    have := Nat.pos_of_ne_zero (NeZero.ne period); omega
  have h := rightCopy_mem D period Cy positive (period - 1) 1 period hp
  have h' := local_adjoint Cy conj keep h
  rw [Matrix.conjTranspose_conjTranspose, currents_rightWord_period] at h'
  exact h'

include conj keep in
/-- **The source turns `H̄ : R_{-1} → Vᵛ` and `H : R_1 → V` side by side are realisable.** -/
theorem turnPair_realisableK' :
    ((rightLetterWord D period (period - 1)).tensor (rightLetterWord D period 1)).Realisable
      (((dualLegCharts M).legWord true).tensor ((dualLegCharts M).legWord false))
      ((core D.presentation).map star ⊗ₖ core D.presentation) := by
  have hu : (baseCurrent D period true 1).2 = -1 := by
    simp [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge]
  have ho : (baseCurrent D period false 1).1 = 1 := by
    simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge]
  have hH := sourceTurn_mem_pin (R := LP) hu ho
  have hHb := local_conjugate C conj keep hH
  rw [wordPinChart_letter_real, wordPinChart_letter_real] at hHb
  have hc1 : -(currents (.letter ((true, baseCurrent D period true 1) : Letter LP) : Word (Letter LP))) =
      currents (rightWord D period (period - 1)) := by
    funext j
    show -baseCurrent D period true 1 = baseCurrent D period true (period - 1)
    rw [baseCurrent_right_pred_neg]
  have hc2 : -(currents (.letter ((false, baseCurrent D period false 1) : Letter LP) : Word (Letter LP))) =
      currents (leftWord D period (period - 1)) := by
    funext j
    show -baseCurrent D period false 1 = baseCurrent D period false (period - 1)
    rw [baseCurrent_left_pred_neg]
  rw [hc1, hc2] at hHb
  have h1 : (rightLetterWord D period 1).Realisable ((dualLegCharts M).legWord false) (core D.presentation) := hH
  have h2 : (rightLetterWord D period (period - 1)).Realisable ((dualLegCharts M).legWord true)
      ((core D.presentation).map star) := hHb
  exact h2.tensor h1

include conj keep in
/-- **The pair of legs `Vᵛ ⊗ V` is the string `Vᵛ V`** of the charts `K′`. -/
theorem pairToStr_realisableK' (positive : 0 < q) :
    (((dualLegCharts M).legWord true).tensor ((dualLegCharts M).legWord false)).Realisable
      ((dualLegCharts M).legString [true, false]) (pairToStr (q := q)) := by
  have hT := legWord_wireK' M C positive true
  have hF := legWord_wireK' M C positive false
  refine (hT.tensor (hF.unitRight C conj keep)).of_eq ?_
  ext w p
  change _ = (if w.1 = p.1 ∧ w.2.1 = p.2 then (1 : ℂ) else 0)
  simp only [ Matrix.kroneckerMap_apply, Matrix.one_apply, coordRelabel_apply, Matrix.of_apply,
    Equiv.prodPUnit_apply]
  by_cases h1 : w.1 = p.1 <;> by_cases h2 : w.2.1 = p.2 <;> simp [h1, h2]

/-- **`ȷ′` on the legs**: `e_φ ↦ ȷ′(e_φ)`, the transpose of the matrix of the fine class, as a map from the fine
wire of the side `b` to `Vᵛ V`. -/
def jmathLegK' (b : Bool) : Matrix (strType q [true, false]) (fineWire d b) ℂ :=
  Matrix.of fun w φ => classDiag M d b φ w.2.1 w.1

theorem jmathLegK'_eq_classLegK' (b : Bool) : jmathLegK' M d b = classLegK' M d b := rfl

/-- At the rows, `ȷ′` is `ȷ`: the matrix of a fine class of rows is diagonal. -/
theorem jmathLegK'_false : jmathLegK' M d false = jmathLeg M d false := by
  ext w φ
  simp only [jmathLegK', jmathLeg, classDiag, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : w.2.1 = w.1
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

include xfer conj keep in
/-- **`ȷ′` on the legs is realisable**, from the fine wire of the side `b` to the string `Vᵛ V` of the charts `K′`. -/
theorem jmathLeg_realisableK' (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n) (positive : 0 < q) (b : Bool) :
    (fineWord M d b).Realisable ((dualLegCharts M).legString [true, false]) (jmathLegK' M d b) := by
  rw [jmathLegK'_eq_classLegK']
  have hP := pairToStr_realisableK' M conj keep positive
  have hlp : legPair (q := q) = pairToStr (q := q) := rfl
  cases b
  · obtain ⟨t, ht⟩ := roots _ (Nat.div_le_self (Fintype.card (Fin q)) pair.rightSupport.card |>.trans (by simp))
    have hne : t ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ht
      have hpos : (0 : ℝ) < Real.sqrt ((Fintype.card (Fin q) / pair.rightSupport.card : ℕ) : ℝ) := by
        apply Real.sqrt_pos.mpr
        have : 0 < Fintype.card (Fin q) / pair.rightSupport.card := by
          have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨S.charts.right.referenceClass⟩
          exact Fin.pos'
        exact_mod_cast this
      have := congrArg Complex.re ht
      simp [balancedCopyScale] at this
      simp only [Fintype.card_fin] at hpos
      linarith
    have h := (((fineIncl_realisable M xfer d false).comp (leftCup_realisableK' M conj keep positive)).comp hP).smul
      hne
    refine h.of_eq ?_
    rw [ht, classLegK'_false, hlp, ← classScale_inv]
    simp only [Matrix.mul_assoc]
  · obtain ⟨t, ht⟩ := roots _ (Nat.div_le_self (Fintype.card (Fin q)) pair.leftSupport.card |>.trans (by simp))
    have hn : 0 < Fintype.card (Fin q) / pair.leftSupport.card := by
      have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨S.charts.left.referenceClass⟩
      exact Fin.pos'
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp positive)
    have hb : balancedCopyScale (Fintype.card (Fin q) / pair.leftSupport.card) ≠ 0 := by
      unfold balancedCopyScale
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn))
    have hne : (q : D.presentation.field.K)⁻¹ * t ≠ 0 := by
      intro h0
      have e := congrArg D.presentation.field.complexEmbedding h0
      rw [map_zero, map_mul, map_inv₀, map_natCast, ht] at e
      exact mul_ne_zero (inv_ne_zero hq) hb e
    have h := ((((fineIncl_realisable M xfer d true).comp (rightCup_realisableK' conj keep C positive)).comp
      (turnPair_realisableK' M conj keep)).comp hP).smul hne
    refine h.of_eq ?_
    rw [classLegK'_true, hlp, map_mul, map_inv₀, map_natCast, ht, ← classScale_inv]
    have hsq : ((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹ = (q : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]
      push_cast
      rfl
    rw [hsq]
    simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
