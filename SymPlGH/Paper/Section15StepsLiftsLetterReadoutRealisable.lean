module

public import SymPlGH.Paper.Section15StepsLiftsRealisationRealisable
public import SymPlGH.Paper.Section15StepsLiftsLetterReadout

/-!
# Section 15.11, group D8: the action `ȷ` of a fine letter on the leg is realisable (Lemma 15.46, proof)

For a fine class `φ` of rows, `ȷ(e_φ) = ∑_{x ∈ φ} e_x ⊗ ē_x` is the inclusion of the fine wire of rows into the
leg `A = L_0` of grade zero (the fine chart is the pin chart of the leg followed by the incidence of the classes),
followed by the copying `A → V ⊗ Vᵛ`, the adjoint of the coordinate product of the letters of the grades `1` and
`-1`. For a fine class `ψ` of columns, `ȷ(e_ψ) = q⁻¹ ∑_{z ∈ ψ} H e_z ⊗ H̄ e_z` is the inclusion of the fine wire
of columns into the right letter of grade zero, the copying into the right letters of the grades `1` and `-1`,
and the source turns `H` and `H̄` onto `V` and `Vᵛ`.

* `pinWord b`: the pin of the shore `b` at the current `0`, a wire read on one terminal.
* `fineIncl_realisable`: the inclusion of the fine wire of the side `b` into the pin of its shore.
* `leftCup_realisable`, `rightCup_realisable`: the copyings `L_0 → V ⊗ Vᵛ` and `R_0 → R_1 ⊗ R_{-1}`.
* `turnPair_realisable`: `H ⊗ H̄ : R_1 ⊗ R_{-1} → V ⊗ Vᵛ`.
* `jmathLeg`, `jmathLeg_realisable`: `ȷ` on the leg, `e_φ ↦ ȷ(e_φ)` as a map from the fine wire to `V Vᵛ`.
* `jmath_realisable`: `ȷ` with the lists adjoined, cut by the place, is realisable from the fine wire to
  `𝒩 ⊗ V Vᵛ`.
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

variable (D period) in
/-- **The pin of the shore `b` at the current `0`**, a wire read on one terminal. -/
def pinWord (b : Bool) : WordChart LP (Fin q) :=
  ⟨1, fun _ => b, 0, physicalPinChart (shorePinEmbedding b), physicalPinChart_isometry _⟩

/-- The fine wire of the side `b` read on the boundary. -/
def fineWord (b : Bool) : WordChart LP (fineWire d b) :=
  Bool.rec (motive := fun b => WordChart LP (fineWire d b)) (shoreFineWires M d).wordL (shoreFineWires M d).wordR b

include xfer in
/-- **The inclusion of the fine wire of the side `b` into the pin of its shore is realisable**: the fine chart is
the pin chart followed by the incidence of the classes. -/
theorem fineIncl_realisable (b : Bool) :
    (fineWord M d b).Realisable (pinWord D period b)
      (Bool.rec (motive := fun b => Matrix (Fin q) (fineWire d b) ℂ) (fineIncidence S.charts.right)
        (fineIncidence S.charts.left) b) := by
  cases b
  · have h := fineWireL_wire (M := M) xfer d
    have hs : d.F.shore false = false := by rw [d.shore]; rfl
    change 1 ∈ (LP).currentCodeMapBank (fun _ => d.F.shore false) (fun _ => d.F.shore false) 0 0
      (d.F.chart false) (d.F.chart false) at h
    change fineIncidence S.charts.right ∈ (LP).currentCodeMapBank (fun _ => d.F.shore false) (fun _ => false) 0 0
      (d.F.chart false) (physicalPinChart (shorePinEmbedding false))
    rw [hs, d.chartL] at h ⊢
    obtain ⟨G, s, hs', ht⟩ := h
    refine ⟨G, s, hs', ht.trans ?_⟩
    erw [Matrix.mul_one]
    rfl
  · have h := fineWireR_wire (M := M) xfer d
    have hs : d.F.shore true = true := by rw [d.shore]; rfl
    change 1 ∈ (LP).currentCodeMapBank (fun _ => d.F.shore true) (fun _ => d.F.shore true) 0 0
      (d.F.chart true) (d.F.chart true) at h
    change fineIncidence S.charts.left ∈ (LP).currentCodeMapBank (fun _ => d.F.shore true) (fun _ => true) 0 0
      (d.F.chart true) (physicalPinChart (shorePinEmbedding true))
    rw [hs, d.chartR] at h ⊢
    obtain ⟨G, s, hs', ht⟩ := h
    refine ⟨G, s, hs', ht.trans ?_⟩
    erw [Matrix.mul_one]
    rfl

variable (D period) in
/-- **The right letter of the grade `n`**, read by its pin chart. -/
def rightLetterWord (n : ℕ) : WordChart LP (Fin q) :=
  ⟨len (rightWord D period n), shores (rightWord D period n), currents (rightWord D period n),
    wordPinChart (rightWord D period n), wordPinChart_iso _⟩

theorem currents_leftWord_period : currents (leftWord D period period) = (0 : Fin 1 → (LP).PortCurrent) := by
  funext i
  show baseCurrent D period false period = 0
  rw [baseCurrent_left_period]
  simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge]

theorem currents_rightWord_period : currents (rightWord D period period) = (0 : Fin 1 → (LP).PortCurrent) := by
  funext i
  show baseCurrent D period true period = 0
  rw [baseCurrent_right_period]
  simp [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge]

include conj keep in
/-- **The copying `L_0 → V ⊗ Vᵛ`, `e_x ↦ e_x ⊗ ē_x`, is realisable**: the adjoint of the coordinate product of the
letters of the grades `1` and `-1`. -/
theorem leftCup_realisable (positive : 0 < q) :
    (pinWord D period false).Realisable (((shoreKindCharts M).legWord true).tensor ((shoreKindCharts M).legWord false))
      (coordinateCopy (C := Fin q)) := by
  have hp : 1 + (period - 1) = period := by
    have := Nat.pos_of_ne_zero (NeZero.ne period); omega
  have h := leftCopy_mem D period C positive 1 (period - 1) period hp
  have h' := local_adjoint C conj keep h
  rw [Matrix.conjTranspose_conjTranspose, currents_leftWord_period] at h'
  exact h'

include conj keep in
/-- **The copying `R_0 → R_1 ⊗ R_{-1}`, `e_z ↦ e_z ⊗ ē_z`, is realisable.** -/
theorem rightCup_realisable (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    (pinWord D period true).Realisable ((rightLetterWord D period 1).tensor (rightLetterWord D period (period - 1)))
      (coordinateCopy (C := Fin q)) := by
  have hp : 1 + (period - 1) = period := by
    have := Nat.pos_of_ne_zero (NeZero.ne period); omega
  have h := rightCopy_mem D period Cy positive 1 (period - 1) period hp
  have h' := local_adjoint Cy conj keep h
  rw [Matrix.conjTranspose_conjTranspose, currents_rightWord_period] at h'
  exact h'

include conj keep in
/-- **The source turns `H : R_1 → V` and `H̄ : R_{-1} → Vᵛ` side by side are realisable.** -/
theorem turnPair_realisable :
    ((rightLetterWord D period 1).tensor (rightLetterWord D period (period - 1))).Realisable
      (((shoreKindCharts M).legWord true).tensor ((shoreKindCharts M).legWord false))
      (core D.presentation ⊗ₖ (core D.presentation).map star) := by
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
  have h1 : (rightLetterWord D period 1).Realisable ((shoreKindCharts M).legWord true) (core D.presentation) := hH
  have h2 : (rightLetterWord D period (period - 1)).Realisable ((shoreKindCharts M).legWord false)
      ((core D.presentation).map star) := hHb
  exact h1.tensor h2

/-- **`ȷ` on the leg**: `e_φ ↦ ȷ(e_φ)`, a map from the fine wire of the side `b` to `V Vᵛ`. -/
def jmathLeg (b : Bool) : Matrix (strType q [true, false]) (fineWire d b) ℂ :=
  Matrix.of fun w φ => classDiag M d b φ w.1 w.2.1

/-- The string `V Vᵛ` read as the pair of its legs. -/
def pairToStr : Matrix (strType q [true, false]) (Fin q × Fin q) ℂ :=
  Matrix.of fun w p => if w.1 = p.1 ∧ w.2.1 = p.2 then 1 else 0

theorem jmathLeg_false :
    jmathLeg M d false = (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))⁻¹ •
      (pairToStr (q := q) * coordinateCopy (C := Fin q) * fineIncidence S.charts.right) := by
  ext w φ
  have hs : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ≠ 0 := by
    haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨S.charts.right.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  simp only [jmathLeg, classDiag, pairToStr, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    coordinateCopy, fineIncidence_apply, Matrix.diagonal_apply, Fintype.sum_prod_type, Prod.mk.injEq, smul_eq_mul]
  simp only [ite_and, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  rw [Finset.sum_eq_single w.1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  by_cases h1 : w.1 = w.2.1
  · simp [h1, hs]
  · simp [h1, Ne.symm h1]

theorem jmathLeg_true :
    jmathLeg M d true = ((((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹) *
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))⁻¹) •
      (pairToStr (q := q) * (core D.presentation ⊗ₖ (core D.presentation).map star) * coordinateCopy (C := Fin q) *
        fineIncidence S.charts.left) := by
  ext w ψ
  have hs : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) ≠ 0 := by
    haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨S.charts.left.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  simp only [jmathLeg, classDiag, normEdge, pairToStr, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    coordinateCopy, fineIncidence_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, Fintype.sum_prod_type, Prod.mk.injEq, smul_eq_mul, ite_and, ite_mul, mul_ite, one_mul, zero_mul,
    mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel, star_mul', Matrix.star_apply]
  have hr : star (((Real.sqrt q : ℝ) : ℂ)⁻¹) = ((Real.sqrt q : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · field_simp
  · simp

include conj keep in
/-- **The pair of legs `V ⊗ Vᵛ` is the string `V Vᵛ`.** -/
theorem pairToStr_realisable (positive : 0 < q) :
    (((shoreKindCharts M).legWord true).tensor ((shoreKindCharts M).legWord false)).Realisable
      ((shoreKindCharts M).legString [true, false]) (pairToStr (q := q)) := by
  have hT := legWord_wire (M := M) C positive true
  have hF := legWord_wire (M := M) C positive false
  refine (hT.tensor (hF.unitRight C conj keep)).of_eq ?_
  ext w p
  change _ = (if w.1 = p.1 ∧ w.2.1 = p.2 then (1 : ℂ) else 0)
  simp only [ Matrix.kroneckerMap_apply, Matrix.one_apply, coordRelabel_apply, Matrix.of_apply,
    Equiv.prodPUnit_apply]
  by_cases h1 : w.1 = p.1 <;> by_cases h2 : w.2.1 = p.2 <;> simp [h1, h2]

theorem classScale_inv (n : ℕ) : (hadamardClassScale (Fin n))⁻¹ = balancedCopyScale n := by
  simp [hadamardClassScale, balancedCopyScale]

include xfer conj keep in
/-- **`ȷ` on the leg is realisable**, from the fine wire of the side `b` to the string `V Vᵛ`. -/
theorem jmathLeg_realisable (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n) (positive : 0 < q) (b : Bool) :
    (fineWord M d b).Realisable ((shoreKindCharts M).legString [true, false]) (jmathLeg M d b) := by
  have hP := pairToStr_realisable M conj keep positive
  cases b
  · obtain ⟨t, ht⟩ := roots _ (Nat.div_le_self (Fintype.card (Fin q)) pair.rightSupport.card |>.trans (by simp))
    have hne : t ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ht
      have hpos : (0 : ℝ) < Real.sqrt ((Fintype.card (Fin q) / pair.rightSupport.card : ℕ) : ℝ) := by
        apply Real.sqrt_pos.mpr
        have : 0 < Fintype.card (Fin q) / pair.rightSupport.card := by
          haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨S.charts.right.referenceClass⟩
          exact Fin.pos'
        exact_mod_cast this
      have := congrArg Complex.re ht
      simp [balancedCopyScale] at this
      simp only [Fintype.card_fin] at hpos
      linarith
    have h := (((fineIncl_realisable M xfer d false).comp (leftCup_realisable M conj keep positive)).comp hP).smul hne
    refine h.of_eq ?_
    rw [ht, jmathLeg_false, ← classScale_inv]
    simp only [Matrix.mul_assoc]
  · obtain ⟨t, ht⟩ := roots _ (Nat.div_le_self (Fintype.card (Fin q)) pair.leftSupport.card |>.trans (by simp))
    have hn : 0 < Fintype.card (Fin q) / pair.leftSupport.card := by
      haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨S.charts.left.referenceClass⟩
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
    have h := ((((fineIncl_realisable M xfer d true).comp (rightCup_realisable conj keep C positive)).comp
      (turnPair_realisable M conj keep)).comp hP).smul hne
    refine h.of_eq ?_
    rw [jmathLeg_true, map_mul, map_inv₀, map_natCast, ht, ← classScale_inv]
    have hsq : ((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹ = (q : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]
      push_cast
      rfl
    rw [hsq]
    simp only [Matrix.mul_assoc]

include xfer in
/-- The identity of the fine wire of the side `b` is realisable. -/
theorem fineWord_wire (b : Bool) : (fineWord M d b).Realisable (fineWord M d b) 1 := by
  cases b
  · exact fineWireL_wire (M := M) xfer d
  · exact fineWireR_wire (M := M) xfer d

include xfer conj keep in
/-- **The action `ȷ` of a fine letter, with the lists adjoined and cut by the place, is realisable**
(Lemma 15.46, proof), from the fine wire of the letter to `𝒩 ⊗ V Vᵛ`, when the unit of the list algebra and the
projection `(V Vᵛ)^c` onto the strings returning to the place are. -/
theorem jmath_realisable (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n) (positive : 0 < q) {N : ℕ}
    (sort : Fin (N + 1) → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hunit : UnitRealisable (M := M) (sort := sort))
    (hret : (shoreKindCharts M).Realisable sort [true, false] [true, false]
      (returning (shoreKindCharts M) sort pc [true, false]))
    (l : FineLetter) :
    (fineWord M d l.1).Realisable (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [true, false]))
      (jmath M d sort pc l) := by
  have h1 := (fineWord_wire M xfer d l.1).unitLeft
  have h2 := hunit.tensor (jmathLeg_realisable M xfer conj keep d roots positive l.1)
  refine ((h1.comp h2).comp hret).of_eq ?_
  unfold jmath
  congr 1
  ext z φ
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [coordRelabel_apply, Matrix.kroneckerMap_apply, jmathLeg, jmathVec]

include xfer conj keep in
/-- **The readout of a single fine letter is realisable** (Lemma 15.46, proof):
`J = ε_{Vᵛ V Vᵛ, V} (ε_{Vᵛ, V Vᵛ} (1_H ⊗ ȷ) ⊗ 1_M)` from `H ⊗ D ⊗ M` to `𝒩 ⊗ Vᵛ V Vᵛ V`. -/
theorem letterReadout_realisable (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n) (positive : 0 < q) {N : ℕ}
    (sort : Fin (N + 1) → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hunit : UnitRealisable (M := M) (sort := sort)) (hconc : ConcatsRealisable (M := M) (sort := sort))
    (hret : (shoreKindCharts M).Realisable sort [true, false] [true, false]
      (returning (shoreKindCharts M) sort pc [true, false]))
    (l : FineLetter) :
    ((((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [false])).tensor
        ((fineWord M d l.1).tensor (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString [true])))).Realisable
      (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString realString))
      (letterReadout M d sort pc l) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have a := Realisable.assocL hH (fineWord_wire M xfer d l.1) hM
  have j := hH.tensor (jmath_realisable M xfer conj keep d roots positive sort pc hunit hret l)
  have e1 := (j.comp (hconc [false] [true, false])).tensor hM
  have e2 := hconc [false, true, false] [true]
  refine ((a.comp e1).comp e2).of_eq ?_
  unfold letterReadout
  rw [← mul_coordRelabel, Matrix.mul_assoc]
  rfl

end SymPlGH.Paper.Section15Steps
