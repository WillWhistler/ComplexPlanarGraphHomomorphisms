module

public import SymPlGH.Paper.Section15StepsColumnsListBanks

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.36 (7e) on the other side: the passage `c_{𝒱'}` through `𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'` is
realisable

The fine classes of columns `D_R` pass the letters of `𝒱'` by realisable maps of the local palette:

* `maskedPassage_localC`: the masked passage of the T-form (06 Q175(b) on the transposed palette, read back through
  the exchange of the shores) is a member, its masked leg a left letter at the current `(1, 0)`;
* `cornerPass_localC`, `cornerPass_memC`: the corner passage `c'` of the mirror shore, its conjugate mate, carried to
  `V_(R,-1)` by the adjoint source turn `Hᴴ`;
* `mateCornerPass_memC`: the mate `c̄'`, the conjugate masked passage, carried to `V_(R,1)` by the turn `Hᵀ`;
* `hostZPassR_mem`: the passage `c_{Z'} = (1 ⊗ S')(σ' ⊗ 1)` through the host, carried by the chart `G'`;
* `list_exchange_memC`: the exchange of `D_R` and the list wire of the left kind;
* `transferAmbPass_memC`, `transferRangeProj_mem_letterC`: `c_{𝒱'}` and `Q_ι` letter by letter;
* `transfer_finitePowerRaysC`: **the finite-type input of Lemma 13.3 for `Q_ι`** on the other side.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The negative of an appended family** is the appended negatives. -/
theorem neg_fin_append {G : Type} [AddGroup G] {a b : ℕ} (u : Fin a → G) (v : Fin b → G) :
    -(Fin.append u v) = Fin.append (-u) (-v) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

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

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "sR" n => shores (rightWord D period n)
local notation "cR" n => currents (rightWord D period n)

/-! ### The masked passage of the T-form and the corner passage of the mirror shore -/

/-- **The corner passage of the mirror shore is the conjugate mate of the masked passage of the T-form.** -/
theorem cornerPassC_eq_mate :
    Corner.cornerPassC M =
      (checkerboardMatePassage (S.charts.leftForm.chargedFineCrossing M.fieldRefL)).map star := by
  show (S.charts.leftForm.chargedFineCrossing (star M.fieldRefL)).map star = _
  unfold MaskedDoubleHadamardForm.chargedFineCrossing
  rw [mate_transport_diagonal _ (checkerboardSourceCrossing_mate _)]

/-- The chart of the fine classes of columns `D_R` at the local palette: the pin of `A_R` and the fine incidence. -/
abbrev dChartR := wordPinChart (rightHostAR M).word * fineIncidence S.charts.left

theorem d_isoR : (dChartR M)ᴴ * dChartR M = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wordPinChart _)ᴴ, wordPinChart_iso,
    Matrix.one_mul, fineIncidence_isometry]

/-- The masked left chart `K E'` of the corner wire before the edge: the left pin and the reference mask of `T`. -/
abbrev maskChartL := physicalPinChart (FieldReaderCycle.leftColourEmbedding q q) * S.charts.left.referenceMaskInclusion

/-- The current of the left letter carrying the flat field of the T-form. -/
abbrev fieldUpL : (LP).PortCurrent := (1, 0)

theorem fieldCurrentT_snd : (M.X.transpose.placedFieldR.gadget.portCurrent 0).2 = 1 := by
  have h := M.X.transpose.placedFieldR.compensated
  rw [ResidueBoundaryGadget.unaryCurrent_right] at h
  exact neg_injective h

theorem fieldCastT :
    ZMod.castHom hl (ZMod (LP).leftOrder) (M.X.transpose.placedFieldR.gadget.portCurrent 0).2 = 1 := by
  have e : ((M.X.transpose.placedFieldR.gadget.portCurrent 0).2 : ZMod M.X.palette.leftOrder) = 1 :=
    fieldCurrentT_snd M
  exact (congrArg (ZMod.castHom hl (ZMod (LP).leftOrder)) e).trans (map_one _)

include xfer in
/-- **The masked passage of the T-form is a member of the local palette** (06 Q175(b) on the transposed palette, the
shores exchanged), its masked leg the left letter at the current `(1, 0)`. -/
theorem maskedPassage_localC :
    S.charts.leftForm.chargedFineCrossing M.fieldRefL ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (fun _ : Fin 1 => false))
      (Fin.append (fun _ : Fin 1 => false) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (fun _ : Fin 1 => fieldUpL))
      (Fin.append (fun _ : Fin 1 => fieldUpL) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) (maskChartL (S := S))) (orderedProductChart (maskChartL (S := S)) (dChartR M)) := by
  have h0 := (M.X.transpose.maskedPassage S.charts.left S.charts.leftForm).2.2.2
  have h1 := ResiduePalette.currentCodeMapBank_of_transpose (R := M.X.palette) h0
  simp only [orderedProductChart_swap, submatrix_swap_mul, leftColour_pinChart_swap, control_pinChart_swap] at h1
  have hs1 : (Bool.not ∘ Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)) =
      Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) := by
    funext j
    fin_cases j <;> rfl
  have hs2 : (Bool.not ∘ Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)) =
      Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) := by
    funext j
    fin_cases j <;> rfl
  rw [hs1, hs2] at h1
  have h2 := xfer h1
  refine currentCodeMapBank_retarget _ h2 ?_ ?_
  · intro i
    fin_cases i
    · change ((baseCurrent D period true 0) - reduceCurrent (LP) hl hr (Prod.swap 0)).2 = 0
      simp [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge, reduceCurrent]
    · change ((fieldUpL : (LP).PortCurrent) -
        reduceCurrent (LP) hl hr (Prod.swap (M.X.transpose.placedFieldR.gadget.portCurrent 0))).1 = 0
      simp only [reduceCurrent, Prod.fst_sub]
      change (1 : ZMod (LP).leftOrder) - ZMod.castHom hl _ (M.X.transpose.placedFieldR.gadget.portCurrent 0).2 = 0
      exact sub_eq_zero.mpr (fieldCastT M).symm
  · intro i
    fin_cases i
    · change (reduceCurrent (LP) hl hr (Prod.swap (M.X.transpose.placedFieldR.gadget.portCurrent 0)) -
        (fieldUpL : (LP).PortCurrent)).1 = 0
      simp only [reduceCurrent, Prod.fst_sub]
      change ZMod.castHom hl _ (M.X.transpose.placedFieldR.gadget.portCurrent 0).2 - (1 : ZMod (LP).leftOrder) = 0
      exact sub_eq_zero.mpr (fieldCastT M)
    · change (reduceCurrent (LP) hl hr (Prod.swap 0) - baseCurrent D period true 0).2 = 0
      simp [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge, reduceCurrent]

theorem dR_real : (dChartR M).map star = dChartR M :=
  SymmetricCycleRead.finePhysicalChart_real S.charts.left (FieldReaderCycle.controlEmbedding q q)

theorem dR_realC : (dChartR M).map (starRingEnd ℂ) = dChartR M :=
  SymmetricCycleRead.finePhysicalChart_real S.charts.left (FieldReaderCycle.controlEmbedding q q)

theorem maskL_real : (maskChartL (S := S)).map star = maskChartL (S := S) := by
  ext x i
  simp only [maskChartL, Matrix.map_apply, Matrix.mul_apply, physicalPinChart,
    MaskedHadamardClassNumbering.referenceMaskInclusion, Matrix.of_apply, star_sum, star_mul',
    apply_ite star, star_one, star_zero]

theorem maskL_realC : (maskChartL (S := S)).map (starRingEnd ℂ) = maskChartL (S := S) :=
  maskL_real

theorem neg_currents_rightHostAR : -(currents (rightHostAR M).word) = currents (rightHostAR M).word := by
  funext i
  show -(((0 : ZMod (LP).leftOrder), -((0 : ℕ) : ZMod (LP).rightOrder))) =
    ((0 : ZMod (LP).leftOrder), -((0 : ℕ) : ZMod (LP).rightOrder))
  simp

/-- The masked left chart at any current is real. -/
theorem maskW_real (c c' : (LP).PortCurrent) :
    (wordPinChart (.letter (false, c) : Word (Letter LP)) * S.charts.left.referenceMaskInclusion).map star =
      wordPinChart (.letter (false, c') : Word (Letter LP)) * S.charts.left.referenceMaskInclusion :=
  maskL_real

include xfer conj keep in
/-- **The conjugate masked passage is a member**, at the masked left chart at the current `-(1, 0)`. -/
theorem maskedConj_localC :
    (S.charts.leftForm.chargedFineCrossing M.fieldRefL).map star ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (.letter (false, -fieldUpL) : Word (Letter LP))))
      (Fin.append (shores (.letter (false, -fieldUpL) : Word (Letter LP))) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (.letter (false, -fieldUpL) : Word (Letter LP))))
      (Fin.append (currents (.letter (false, -fieldUpL) : Word (Letter LP))) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) (wordPinChart (.letter (false, -fieldUpL) : Word (Letter LP)) *
        S.charts.left.referenceMaskInclusion))
      (orderedProductChart (wordPinChart (.letter (false, -fieldUpL) : Word (Letter LP)) *
        S.charts.left.referenceMaskInclusion) (dChartR M)) := by
  have c := local_conjugate C conj keep (maskedPassage_localC M xfer)
  rw [neg_fin_append, neg_fin_append, neg_currents_rightHostAR M, orderedProductChart_map_star,
    orderedProductChart_map_star, dR_realC, maskL_realC] at c
  exact c

/-- **The corner passage of the mirror shore is the opposite turn of the conjugate masked passage.** -/
theorem cornerPassC_eq_probe :
    Corner.cornerPassC M = oppositeProbePassage ((S.charts.leftForm.chargedFineCrossing M.fieldRefL).map star) := by
  rw [cornerPassC_eq_mate]
  ext ⟨i, a⟩ ⟨b, j⟩
  rfl

include xfer conj keep in
/-- **The corner passage `c'` of the mirror shore is a member of the local palette**, at the conjugate masked left
chart at the current `(1, 0)`: the opposite turn of the conjugate masked passage. -/
theorem cornerPass_localC :
    Corner.cornerPassC M ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (.letter (false, -fieldUpL) : Word (Letter LP))))
      (Fin.append (shores (.letter (false, -fieldUpL) : Word (Letter LP))) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (-currents (.letter (false, -fieldUpL) : Word (Letter LP))))
      (Fin.append (-currents (.letter (false, -fieldUpL) : Word (Letter LP))) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) ((wordPinChart (.letter (false, -fieldUpL) : Word (Letter LP)) *
        S.charts.left.referenceMaskInclusion).map star))
      (orderedProductChart ((wordPinChart (.letter (false, -fieldUpL) : Word (Letter LP)) *
        S.charts.left.referenceMaskInclusion).map star) (dChartR M)) := by
  have h := maskedConj_localC M xfer conj keep
  rw [rightHostAR_currents M] at h ⊢
  have o := (LP).currentCodeMapBank_oppositeOneSiteProbe (dR_real M) h
  rw [cornerPassC_eq_probe]
  exact o

/-! ### The source turns of the mirror leg -/

/-- **The conjugate masked source of the left chart is the adjoint source turn on the reference mask**, scaled by
`1/√q`. -/
theorem cornerUR_eq_turn :
    Corner.cornerUR S.charts =
      hadamardClassScale (Fin q) • ((turnMat (D := D))ᴴ * S.charts.left.referenceMaskInclusion) := by
  ext y s
  simp only [Corner.cornerUR, Matrix.map_apply, MaskedHadamardClassNumbering.maskedSource,
    MaskedDoubleHadamardForm.normalizedSource, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, MaskedHadamardClassNumbering.referenceMaskInclusion_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_mul',
    hadamardClassScale_adjoint]

/-- **The masked source of the left chart is the transposed source turn on the reference mask**, scaled by `1/√q`. -/
theorem cornerURBar_eq_turn :
    (Corner.cornerUR S.charts).map star =
      hadamardClassScale (Fin q) • ((turnMat (D := D))ᵀ * S.charts.left.referenceMaskInclusion) := by
  rw [cornerUR_eq_turn]
  ext y s
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, star_mul', star_sum,
    hadamardClassScale_adjoint, MaskedHadamardClassNumbering.referenceMaskInclusion_apply, apply_ite star,
    star_one, star_zero, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_star]

include conj keep in
/-- **The adjoint source turn from a left letter of current `(1, *)` to `V_(R,-1)` is a member.** -/
theorem turnAdj_mem (Cy : FramedCyclicPresentation D period) (o : (LP).PortCurrent) (ho : o.1 = 1) :
    (turnMat (D := D))ᴴ ∈ (LP).currentCodeMapBank (shores (.letter (false, o) : Word (Letter LP)))
      (sR 1) (currents (.letter (false, o) : Word (Letter LP))) (cR 1)
      (wordPinChart (.letter (false, o) : Word (Letter LP))) (legChartR D period 1) :=
  local_adjoint Cy conj keep (sourceTurn_mem_pin (R := LP) (u := baseCurrent D period true 1) (o := o)
    (by simp [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge]) ho)

include conj keep in
/-- **The transposed source turn from the left letter of current `-(1, 0)` to `V_(R,1)` is a member.** -/
theorem turnT_mem (Cy : FramedCyclicPresentation D period) :
    (turnMat (D := D))ᵀ ∈ (LP).currentCodeMapBank (shores (.letter (false, -fieldUpL) : Word (Letter LP)))
      (sR (period - 1)) (currents (.letter (false, -fieldUpL) : Word (Letter LP))) (cR (period - 1))
      (wordPinChart (.letter (false, -fieldUpL) : Word (Letter LP))) (legChartR D period (period - 1)) := by
  have h := local_conjugate Cy conj keep (turnAdj_mem conj keep Cy fieldUpL rfl)
  have hc1 : -(currents (.letter (false, fieldUpL) : Word (Letter LP))) =
      currents (.letter (false, -fieldUpL) : Word (Letter LP)) := by
    funext j
    rfl
  have hc2 : -(cR 1) = cR (period - 1) := by
    funext j
    exact (baseCurrent_right_pred_neg D period).symm
  have hw1 : (wordPinChart (.letter (false, fieldUpL) : Word (Letter LP))).map (starRingEnd ℂ) =
      wordPinChart (.letter (false, -fieldUpL) : Word (Letter LP)) := by
    rw [wordPinChart_letter_real]
    rfl
  have hw2 : (legChartR D period 1).map (starRingEnd ℂ) = legChartR D period (period - 1) := by
    rw [legChartR, wordPinChart_letter_real]
    ext z y
    simp [wordPinChart, physicalPinChart]
    rfl
  rw [hc1, hc2, hw1, hw2] at h
  refine Set.mem_of_eq_of_mem ?_ h
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

include xfer conj keep in
/-- **A passage of the fine classes of columns through the masked left letter, carried by a turn `T` to a right
letter**: if `c` is a member at the masked left chart `W E'` and `T` a member from the left letter to the right
letter, then `c` is a member at the chart `R U` of the right letter, for `U = (1/√q) T E'`. -/
theorem bank_turnTransportC (cw cv : (LP).PortCurrent) (T : Matrix (Fin q) (Fin q) ℂ)
    (hT : T ∈ (LP).currentCodeMapBank (shores (.letter (false, cw) : Word (Letter LP)))
      (shores (.letter (true, cv) : Word (Letter LP))) (currents (.letter (false, cw) : Word (Letter LP)))
      (currents (.letter (true, cv) : Word (Letter LP))) (wordPinChart (.letter (false, cw) : Word (Letter LP)))
      (wordPinChart (.letter (true, cv) : Word (Letter LP))))
    (c : Matrix (pair.leftSupport × pair.leftSupport) (pair.leftSupport × pair.leftSupport) ℂ)
    (K : Matrix (Fin 1 → Fin q ⊕ Fin q) pair.leftSupport ℂ)
    (hK : K = wordPinChart (.letter (false, cw) : Word (Letter LP)) * S.charts.left.referenceMaskInclusion)
    (hc : c ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (.letter (false, cw) : Word (Letter LP))))
      (Fin.append (shores (.letter (false, cw) : Word (Letter LP))) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (.letter (false, cw) : Word (Letter LP))))
      (Fin.append (currents (.letter (false, cw) : Word (Letter LP))) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) K) (orderedProductChart K (dChartR M)))
    (U : Matrix (Fin q) pair.leftSupport ℂ)
    (hU : U = hadamardClassScale (Fin q) • (T * S.charts.left.referenceMaskInclusion)) :
    c ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (.letter (true, cv) : Word (Letter LP))))
      (Fin.append (shores (.letter (true, cv) : Word (Letter LP))) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (.letter (true, cv) : Word (Letter LP))))
      (Fin.append (currents (.letter (true, cv) : Word (Letter LP))) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) (wordPinChart (.letter (true, cv) : Word (Letter LP)) * U))
      (orderedProductChart (wordPinChart (.letter (true, cv) : Word (Letter LP)) * U) (dChartR M)) := by
  subst hK
  set E := S.charts.left.referenceMaskInclusion
  set W := wordPinChart (.letter (false, cw) : Word (Letter LP))
  have c0 : c ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (.letter (false, cw) : Word (Letter LP))))
      (Fin.append (shores (.letter (false, cw) : Word (Letter LP))) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (.letter (false, cw) : Word (Letter LP))))
      (Fin.append (currents (.letter (false, cw) : Word (Letter LP))) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M * (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) (W * E))
      (orderedProductChart (W * E) (dChartR M * (1 : Matrix pair.leftSupport pair.leftSupport ℂ))) := by
    rw [Matrix.mul_one]
    exact hc
  rw [← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker] at c0
  have cE := ((LP).currentCodeMapBank_rechart _ _ _ _ _).mp c0
  have wD := rightFine_wire M xfer
  have inT := (LP).currentCodeMapBank_parallel wD (local_adjoint C conj keep hT)
  have outT := (LP).currentCodeMapBank_parallel hT wD
  have isoW : Wᴴ * W = 1 := wordPinChart_iso _
  have a := (LP).currentCodeMapBank_series (B := orderedProductChart (dChartR M) W)
    (by convert orderedProductChart_isometry _ _ (d_isoR M) isoW) inT cE
  have b := (LP).currentCodeMapBank_series (B := orderedProductChart W (dChartR M))
    (by convert orderedProductChart_isometry _ _ isoW (d_isoR M)) a outT
  have hq : q ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos (Classical.arbitrary pair.leftSupport).1)
  have scaled := ratio_smul_mem_bank b (n := 1) (d := q) one_ne_zero hq
  have target : (U ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * c *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ U)ᴴ =
      ((1 : ℕ) / (q : ℂ)) • ((T ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        ((E ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * c *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ E)ᴴ *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ Tᴴ))) := by
    have hs : hadamardClassScale (Fin q) * hadamardClassScale (Fin q) = (1 : ℕ) / (q : ℂ) := by
      rw [hadamardClassScale_mul_self, Fintype.card_fin, Nat.cast_one, one_div]
    have hL : (U ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) =
        hadamardClassScale (Fin q) • ((T ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
          (E ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ))) := by
      rw [hU, Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hR : ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ U)ᴴ =
        hadamardClassScale (Fin q) • (((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ E)ᴴ *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ Tᴴ)) := by
      calc ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ U)ᴴ
          = (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ Uᴴ := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        _ = (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (hadamardClassScale (Fin q) • (Eᴴ * Tᴴ)) := by
            rw [hU, Matrix.conjTranspose_smul, hadamardClassScale_adjoint, Matrix.conjTranspose_mul]
        _ = hadamardClassScale (Fin q) • (((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ Eᴴ) *
              ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ Tᴴ)) := by
            rw [Matrix.kronecker_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = _ := by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [hL, hR]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, Matrix.mul_assoc]
  rw [← target] at scaled
  rw [← Matrix.mul_one (dChartR M), ← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker]
  exact ((LP).currentCodeMapBank_rechart _ _ _ _ _).mpr scaled

/-! ### The passages through the corner wires -/

/-- The chart of the corner wire `Y' ⊆ V_(R,-1)`: the pin of `V_(R,-1)` and the conjugate masked source `Ū'_m`. -/
abbrev yChartR := legChartR D period 1 * Corner.cornerUR S.charts

include M in
theorem y_isoR :
    (yChartR (D := D) (period := period) (S := S))ᴴ * yChartR (D := D) (period := period) (S := S) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (legChartR D period 1)ᴴ, leg_isoR,
    Matrix.one_mul, Corner.cornerUR_iso M]

include xfer conj keep in
/-- **The passage `c'` of the fine classes of columns through the corner wire `Y' ⊆ V_(R,-1)` is a member**
(Lemma 15.33 on the other side): the corner passage at the masked left chart, carried to `V_(R,-1)` by the adjoint
source turn. -/
theorem cornerPass_memC :
    Corner.cornerPassC M ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (sR 1)) (Fin.append (sR 1) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (cR 1)) (Fin.append (cR 1) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) (yChartR (D := D) (period := period) (S := S)))
      (orderedProductChart (yChartR (D := D) (period := period) (S := S)) (dChartR M)) :=
  bank_turnTransportC M xfer conj keep (-(-fieldUpL)) (baseCurrent D period true 1) (turnMat (D := D))ᴴ
    (turnAdj_mem conj keep C (-(-fieldUpL)) (by rw [neg_neg])) _ _ (maskW_real _ _)
    (cornerPass_localC M xfer conj keep) _ cornerUR_eq_turn

/-- **The mate of the corner passage of the mirror shore is the conjugate masked passage.** -/
theorem stepsMate_cornerPassC :
    SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPassC M) =
      (S.charts.leftForm.chargedFineCrossing M.fieldRefL).map star := by
  have herm := (Corner.cornerPassR_laws M).1.hermitian
  have e : SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPassC M) =
      checkerboardMatePassage (Corner.cornerPassC M) := by
    ext ⟨x, a⟩ ⟨b, y⟩
    have h := congrFun (congrFun (herm b a).eq y) x
    simp only [Matrix.conjTranspose_apply, passageBlock] at h
    simp only [SymPlGH.Paper.StepsDualYB.mate, Matrix.of_apply, Matrix.conjTranspose_apply, checkerboardMatePassage,
      passageBlock]
    exact h
  rw [e, cornerPassC_eq_mate]
  ext ⟨x, a⟩ ⟨b, y⟩
  rfl

/-- The chart of the dual corner wire `Ȳ' ⊆ V_(R,1)`: the pin of `V_(R,1)` and the masked source `U'_m`. -/
abbrev yBarChartR := legChartR D period (period - 1) * (Corner.cornerUR S.charts).map star

include M in
theorem yBar_isoR :
    (yBarChartR (D := D) (period := period) (S := S))ᴴ * yBarChartR (D := D) (period := period) (S := S) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (legChartR D period (period - 1))ᴴ, leg_isoR,
    Matrix.one_mul, conjugateChart_isometry _ (Corner.cornerUR_iso M)]

include xfer conj keep in
/-- **The passage `c̄'` of the fine classes of columns through the dual corner wire `Ȳ' ⊆ V_(R,1)` is a member**:
the conjugate masked passage carried to `V_(R,1)` by the transposed source turn. -/
theorem mateCornerPass_memC :
    SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPassC M) ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (sR (period - 1)))
      (Fin.append (sR (period - 1)) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (cR (period - 1)))
      (Fin.append (cR (period - 1)) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) (yBarChartR (D := D) (period := period) (S := S)))
      (orderedProductChart (yBarChartR (D := D) (period := period) (S := S)) (dChartR M)) := by
  rw [stepsMate_cornerPassC]
  exact bank_turnTransportC M xfer conj keep (-fieldUpL) (baseCurrent D period true (period - 1))
    (turnMat (D := D))ᵀ (turnT_mem conj keep C) _ _ rfl (maskedConj_localC M xfer conj keep) _ cornerURBar_eq_turn

/-! ### The passage through the host of the mirror leg -/

/-- The chart of the host `Z' ⊆ V_(R,-1) ⊗ V_(R,1)`: the pins of `V_(R,-1) V_(R,1)` and the chart `G'`. -/
abbrev zChartR := orderedProductChart (legChartR D period 1) (legChartR D period (period - 1)) *
  Corner.hostZChartR S.charts

include M in
theorem z_isoR :
    (zChartR (D := D) (period := period) (S := S))ᴴ * zChartR (D := D) (period := period) (S := S) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (orderedProductChart _ _)ᴴ,
    orderedProductChart_isometry _ _ (leg_isoR D period 1) (leg_isoR D period (period - 1)), Matrix.one_mul]
  exact M.chartR_iso

theorem al_iso : (wordPinChart (leftHostAL M).word)ᴴ * wordPinChart (leftHostAL M).word = 1 :=
  wordPinChart_iso _

theorem al_wire (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ (LP).currentCodeMapBank (shores (leftHostAL M).word)
      (shores (leftHostAL M).word) (currents (leftHostAL M).word) (currents (leftHostAL M).word)
      (wordPinChart (leftHostAL M).word) (wordPinChart (leftHostAL M).word) := by
  have h := one_mem_bank_pinChart (thetaData Cy positive) (leftHostAL M).word (Equiv.refl _)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id] at h
  exact h

include xfer conj keep roots in
/-- **The passage `c_{Z'} = (1 ⊗ S')(σ' ⊗ 1)` of the fine classes of columns through the host of the mirror leg is a
member** (Lemma 15.35 on the other side): the self-passage `R_R` and the transit `S'`, carried to
`V_(R,-1) V_(R,1)` by the chart `G'`. -/
theorem hostZPassR_mem (positive : 0 < q) :
    Corner.hostZPassR M ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (Fin.append (sR 1) (sR (period - 1))))
      (Fin.append (Fin.append (sR 1) (sR (period - 1))) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (Fin.append (cR 1) (cR (period - 1))))
      (Fin.append (Fin.append (cR 1) (cR (period - 1))) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) (zChartR (D := D) (period := period) (S := S)))
      (orderedProductChart (zChartR (D := D) (period := period) (S := S)) (dChartR M)) := by
  have wD := rightFine_wire M xfer
  have hZ := (LP).currentCodeMapBank_successiveCarrierPassage (d_isoR M) (d_isoR M) (al_iso M) (mirrorRR_mem M xfer)
    (mirrorTransit_mem M xfer) wD (al_wire M C positive)
  have e : Corner.hostZPassR M = successiveCarrierPassage
      ((M.family.exchange true true).exchange.map (starRingEnd ℂ))
      (transitS S.charts.left S.charts.leftForm M.hadamard.transpose) :=
    sideHostPass_eq_successive M.rightSide
  rw [e]
  have G := mirrorChart_mem M xfer positive conj keep roots
  have inT := (LP).currentCodeMapBank_parallel wD (local_adjoint C conj keep G)
  have outT := (LP).currentCodeMapBank_parallel G wD
  have isoDA := orderedProductChart_isometry _ _ (d_isoR M) (al_iso M)
  have a := (LP).currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ (d_isoR M) isoDA) inT hZ
  have b := (LP).currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ isoDA (d_isoR M)) a outT
  rw [← Matrix.mul_one (dChartR M), ← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker]
  refine ((LP).currentCodeMapBank_rechart _ _ _ _ _).mpr ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
  exact b

/-! ### The passage through `𝒱'`, letter by letter -/

/-- **The passage of the list wire of the left kind through `D_R` is the exchange.** -/
theorem list_exchange_eqC (N : ℕ) :
    ((OF).framePassage M.DR (listL (N + 1)))ᴴ =
      coordinateCodeExchange (D := pair.leftSupport) (X := (OF).Tup (listL (N + 1))) := by
  have flip := cableBlocks_leftFlip (1 : Matrix pair.leftSupport pair.leftSupport ℂ)
    (fun i : Fin (N + 1) => M.DR.pass (listL (N + 1) i)) (fun i a b => by
      rw [Matrix.one_mul]
      change passageBlock (M.DR.pass false) a b = _
      rw [M.DR_false]
      exact coordinateCodeExchange_block a b)
  ext ⟨z, s⟩ ⟨s', z'⟩
  have h := congrFun (congrFun (flip z' z) s') s
  rw [Matrix.one_mul] at h
  change star (passageBlock ((OF).framePassage M.DR (listL (N + 1))) z' z s' s) = _
  rw [show passageBlock ((OF).framePassage M.DR (listL (N + 1))) z' z =
      SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i : Fin (N + 1) => M.DR.pass (listL (N + 1) i)) z' z from rfl, h]
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, id, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hz : z' = z
  · subst hz
    by_cases hs : s' = s
    · subst hs; simp
    · simp [hs, Ne.symm hs]
  · simp [hz, Ne.symm hz]

include xfer conj keep in
/-- **The exchange of the fine classes of columns and the list wire of the left kind is a member.** -/
theorem list_exchange_memC (N : ℕ) :
    coordinateCodeExchange (D := pair.leftSupport) (X := (OF).Tup (listL (N + 1))) ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (listWordC D period N)))
      (Fin.append (shores (listWordC D period N)) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (listWordC D period N)))
      (Fin.append (currents (listWordC D period N)) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) (listChartC M N)) (orderedProductChart (listChartC M N) (dChartR M)) := by
  have fp := list_framePassage_memC M xfer N M.DR (d_isoR M) (rightFine_wire M xfer)
    (FineBase.pass_mem xfer (rightFine M xfer) false)
  rw [← list_exchange_eqC M N]
  exact local_adjoint C conj keep fp

include xfer conj keep roots in
/-- The identity of the corner wire `Y'` is a member at its chart. -/
theorem y_wireC (positive : 0 < q) :
    (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ∈ (LP).currentCodeMapBank (sR 1) (sR 1) (cR 1) (cR 1)
      (yChartR (D := D) (period := period) (S := S)) (yChartR (D := D) (period := period) (S := S)) :=
  (LP).currentCodeMapBank_rangeWire (cornerZR_mem M xfer roots conj keep positive)

include xfer conj keep roots in
/-- The identity of the dual corner wire `Ȳ'` is a member at its chart. -/
theorem yBar_wireC (positive : 0 < q) :
    (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ∈ (LP).currentCodeMapBank (sR (period - 1))
      (sR (period - 1)) (cR (period - 1)) (cR (period - 1))
      (yBarChartR (D := D) (period := period) (S := S)) (yBarChartR (D := D) (period := period) (S := S)) := by
  refine (LP).currentCodeMapBank_rangeWire ?_
  have e : (Corner.cornerUR S.charts).map star * ((Corner.cornerUR S.charts).map star)ᴴ =
      (Corner.cornerZR S.charts)ᵀ := by
    ext i j
    simp only [Corner.cornerZR, Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  exact cornerZRT_mem M xfer roots conj keep positive

include xfer conj keep roots in
/-- The identity of the host `Z'` is a member at its chart. -/
theorem z_wireC (positive : 0 < q) :
    (1 : Matrix (pair.leftSupport × Fin q) (pair.leftSupport × Fin q) ℂ) ∈ (LP).currentCodeMapBank
      (Fin.append (sR 1) (sR (period - 1))) (Fin.append (sR 1) (sR (period - 1)))
      (Fin.append (cR 1) (cR (period - 1))) (Fin.append (cR 1) (cR (period - 1)))
      (zChartR (D := D) (period := period) (S := S)) (zChartR (D := D) (period := period) (S := S)) :=
  (LP).currentCodeMapBank_rangeWire (hostGGR_mem M xfer roots conj keep positive)

variable (D period) in
/-- The shores of `𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'`, letter by letter. -/
abbrev vShoresC (N : ℕ) := Fin.append (shores (listWordC D period N))
  (Fin.append (sR (period - 1)) (Fin.append (Fin.append (sR 1) (sR (period - 1))) (sR 1)))

variable (D period) in
/-- The currents of `𝒱'`, letter by letter. -/
abbrev vCurrentsC (N : ℕ) := Fin.append (currents (listWordC D period N))
  (Fin.append (cR (period - 1)) (Fin.append (Fin.append (cR 1) (cR (period - 1))) (cR 1)))

/-- **The chart of `𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'`, letter by letter**: the list wire, the dual corner wire, the host and
the corner wire. -/
abbrev vLetterChartC (N : ℕ) := orderedProductChart (listChartC M N)
  (orderedProductChart (yBarChartR (D := D) (period := period) (S := S))
    (orderedProductChart (zChartR (D := D) (period := period) (S := S))
      (yChartR (D := D) (period := period) (S := S))))

theorem vLetter_isoC (N : ℕ) : (vLetterChartC M N)ᴴ * vLetterChartC M N = 1 :=
  orderedProductChart_isometry _ _ (list_isoC M N) (orderedProductChart_isometry _ _ (yBar_isoR M)
    (orderedProductChart_isometry _ _ (z_isoR M) (y_isoR M)))

include xfer conj keep roots in
/-- **The passage `c_{𝒱'}` of the fine classes of columns through `𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'` is a member**
(Lemma 15.36 on the other side): the exchange with the list wire, then `c̄'`, `c_{Z'}` and `c'`, letter by letter. -/
theorem transferAmbPass_memC (positive : 0 < q) (N : ℕ) :
    Corner.transferAmbPassC M (N + 1) ∈ (LP).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (vShoresC D period N))
      (Fin.append (vShoresC D period N) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (vCurrentsC D period N))
      (Fin.append (vCurrentsC D period N) (currents (rightHostAR M).word))
      (orderedProductChart (dChartR M) (vLetterChartC M N)) (orderedProductChart (vLetterChartC M N) (dChartR M)) := by
  have inner := (LP).currentCodeMapBank_successiveCarrierPassage (d_isoR M) (z_isoR M) (y_isoR M)
    (hostZPassR_mem M xfer roots conj keep positive) (cornerPass_memC M xfer conj keep)
    (z_wireC M xfer roots conj keep positive) (y_wireC M xfer roots conj keep positive)
  have wZY := (LP).currentCodeMapBank_parallel (z_wireC M xfer roots conj keep positive)
    (y_wireC M xfer roots conj keep positive)
  rw [Matrix.one_kronecker_one] at wZY
  have tail := (LP).currentCodeMapBank_successiveCarrierPassage (d_isoR M) (yBar_isoR M)
    (orderedProductChart_isometry _ _ (z_isoR M) (y_isoR M)) (mateCornerPass_memC M xfer conj keep) inner
    (yBar_wireC M xfer roots conj keep positive) wZY
  have wT := (LP).currentCodeMapBank_parallel (yBar_wireC M xfer roots conj keep positive) wZY
  rw [Matrix.one_kronecker_one] at wT
  exact (LP).currentCodeMapBank_successiveCarrierPassage (d_isoR M) (list_isoC M N)
    (orderedProductChart_isometry _ _ (yBar_isoR M) (orderedProductChart_isometry _ _ (z_isoR M) (y_isoR M)))
    (list_exchange_memC M xfer conj keep N) tail (list_wireC M xfer N) wT

/-! ### The projection `Q_ι` letter by letter, and the finite-type input of Lemma 13.3 -/

/-- **The chart `ambChartC * Ξ'` is the letterwise chart of `𝒱'`**, its pins regrouped. -/
theorem vChart_eqC (N : ℕ) (h : len (listWordC D period N) + (len (rightWord D period (period - 1)) +
      (len (rightWord D period 1) + (len (rightWord D period (period - 1)) + len (rightWord D period 1)))) =
    len (listWordC D period N) + (len (rightWord D period (period - 1)) +
      ((len (rightWord D period 1) + len (rightWord D period (period - 1))) + len (rightWord D period 1)))) :
    (vChartC M N).submatrix (fun u => u ∘ Fin.cast h) id = vLetterChartC M N := by
  have hK : orderedProductChart (legChartR D period 1)
      (orderedProductChart (legChartR D period (period - 1)) (legChartR D period 1)) *
      ((Corner.hostZChartR S.charts ⊗ₖ Corner.cornerUR S.charts).submatrix
        (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm id) =
      (orderedProductChart (zChartR (D := D) (period := period) (S := S))
        (yChartR (D := D) (period := period) (S := S))).submatrix
        (fun u => u ∘ Fin.cast (Nat.add_assoc _ _ _)) id := by
    rw [← orderedProductChart_assocRight, Matrix.submatrix_mul_equiv _ _ _ _ _, orderedProductChart_mul_kronecker]
  have e1 : vChartC M N = orderedProductChart (listChartC M N)
      (orderedProductChart (yBarChartR (D := D) (period := period) (S := S))
        ((orderedProductChart (zChartR (D := D) (period := period) (S := S))
          (yChartR (D := D) (period := period) (S := S))).submatrix
          (fun u => u ∘ Fin.cast (Nat.add_assoc _ _ _)) id)) := by
    rw [vChartC, ambEmbed_eq_kroneckerC, ambChartC, orderedProductChart_mul_kronecker, Matrix.mul_one,
      orderedProductChart_mul_kronecker, hK]
  rw [e1, orderedProductChart_submatrix_cast_right, orderedProductChart_submatrix_cast_right,
    Matrix.submatrix_submatrix]
  ext u v
  simp only [Matrix.submatrix_apply, Function.comp_apply, id]
  congr 1

include xfer roots conj keep in
/-- **`Q_ι` is a member at the letterwise chart of `𝒱'`.** -/
theorem transferRangeProj_mem_letterC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferRangeProjC M (N + 1) r ∈ (LP).currentCodeMapBank (vShoresC D period N) (vShoresC D period N)
      (vCurrentsC D period N) (vCurrentsC D period N) (vLetterChartC M N) (vLetterChartC M N) := by
  have hQ := transferRangeProj_memC M xfer roots conj keep positive N r
  have h : len (listWordC D period N) + (len (rightWord D period (period - 1)) +
      ((len (rightWord D period 1) + len (rightWord D period (period - 1))) + len (rightWord D period 1))) =
    len (listWordC D period N) + (len (rightWord D period (period - 1)) +
      (len (rightWord D period 1) + (len (rightWord D period (period - 1)) + len (rightWord D period 1)))) := by
    omega
  have hs : ambShoresC D period N ∘ Fin.cast h = vShoresC D period N := by
    simp only [ambShoresC, vShoresC]
    rw [append_reassoc_inner _ _ _ _ _ h]
  have hc : ambCurrentsC D period N ∘ Fin.cast h = vCurrentsC D period N := by
    simp only [ambCurrentsC, vCurrentsC]
    rw [append_reassoc_inner _ _ _ _ _ h]
  have hch : (vChartC M N).submatrix (fun pins => pins ∘ Fin.cast h.symm) (Equiv.refl _) = vLetterChartC M N := by
    rw [Equiv.coe_refl]
    exact vChart_eqC M N h.symm
  have k := (LP).currentCodeMapBank_recastCuts hQ h h hs hs hc hc (Equiv.refl _) (Equiv.refl _) hch hch
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using k

include xfer roots conj keep in
/-- **The finite-type input of Lemma 13.3 for `Q_ι` on the other side** (Lemma 15.36): the powers of the
projection transported by the passage `c_{𝒱'}` of the fine classes of columns lie on finitely many lines. -/
theorem transfer_finitePowerRaysC (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    FinitePowerRays (transportedProjection (Corner.transferAmbPassC M (N + 1))
      (Corner.transferRangeProjC M (N + 1) r)) := by
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  let Ad : BankAdjointData (LP) := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  exact finitePowerRays_transportedProjection_of_passage Ad (d_isoR M) (vLetter_isoC M N) (vLetter_isoC M N)
    (C.finite_markedRays_of_rawType finite _) (transferAmbPass_memC M xfer roots conj keep positive N)
    (rightFine_wire M xfer) (transferRangeProj_mem_letterC M xfer roots conj keep positive N r)

end SymPlGH.Paper.Section15Steps
