module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreLeftActual
public import SymPlGH.Evaluation.Odd.Structure.SHostBraid
public import SymPlGH.Problem.Cyclic.CyclicPaidFineHostChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The S-host of the left shore is actual (Lemma 15.16)

Lemma 15.16 (the passage `c^S := (I ⊗ S)(R_L ⊗ I)` of `D_L` through `Z_R` is an actual unitary
natural for the product, unit and adjoints of `Z_R`; `Z_R := G_L(D_L ⊗ A_R)`, with `G_L` and `G_R` actual), Lemma 15.16.

The natural maps of the S-host are members of the exact bank at the charts of their base letters:

* `leftRL_mem`: the self-passage `R_L` of `D_L`, the exchange of the fine family transferred to the local palette;
* `leftFourCycle_mem`: the four-cycle `S : D_L ⊗ A_R → A_R ⊗ D_L`, a placed exchange of the fine palette
  (`fourCycle_fine_mem`) transferred to the local palette;
* `leftChart_mem`: the chart `G_L : D_L ⊗ A_R → V ⊗ Vᵛ`, the paid full host chart (`paid_fullHostProductChart`)
  restricted by the fine incidence on the left factor.

Hence the opened self-passage `F(R_L)`, the opened four-cycle `F(S)` and the adjoint opened chart are range-actual
for the base letters (`rangeActual_openedRL`, `rangeActual_openedS`, `rangeActual_chartAdj`): the S-host inputs of the
left shore of the generic chain of a shore (`leftSideInputs`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Kronecker

section Generic

variable {l : ℕ} {P : Presentation l l} (R : ResiduePalette P) {a b : ℕ} {I J J' : Type} [Fintype I] [Fintype J]
  [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool}

/-- **The bank only tests the current of the shore of each letter.** -/
theorem currentCodeMapBank_retarget {p p' : Fin a → R.PortCurrent} {o o' : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Fin l ⊕ Fin l) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin l) J ℂ} {M : Matrix J I ℂ}
    (h : M ∈ R.currentCodeMapBank u v p o A B) (hp : ∀ i, R.CurrentNeutral (u i) (p' i - p i))
    (ho : ∀ i, R.CurrentNeutral (v i) (o i - o' i)) : M ∈ R.currentCodeMapBank u v p' o' A B := by
  obtain ⟨G, s, hs, t⟩ := h
  refine ⟨retargetCurrents G hp ho, s, hs, ?_⟩
  rw [table_retargetCurrents]
  exact t

/-- **A member read through an equal output.** -/
theorem currentCodeMapBank_congr_out {p : Fin a → R.PortCurrent} {o : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Fin l ⊕ Fin l) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin l) J ℂ}
    {B' : Matrix (Fin b → Fin l ⊕ Fin l) J' ℂ} {M : Matrix J I ℂ} {M' : Matrix J' I ℂ}
    (h : M ∈ R.currentCodeMapBank u v p o A B) (e : B * M = B' * M') : M' ∈ R.currentCodeMapBank u v p o A B' := by
  obtain ⟨G, s, hs, t⟩ := h
  exact ⟨G, s, hs, by rw [t, e]⟩

end Generic

section Fine

variable {q : ℕ}

/-- **The four-cycle `S` is a member of the fine palette** at the fine chart of `D_L` and the pin of `A_R`
(Lemma 15.16). -/
theorem fourCycle_fine_mem {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) (hadamard : H.IsHadamard)
    [Nonempty S] :
    fourCycleS CR FR hadamard ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true))
      (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)) 0 0
      (orderedProductChart (physicalPinChart (leftColourEmbedding q q) * fineIncidence CR)
        (physicalPinChart (controlEmbedding q q)))
      (orderedProductChart (physicalPinChart (controlEmbedding q q))
        (physicalPinChart (leftColourEmbedding q q) * fineIncidence CR)) := by
  obtain ⟨Q, R, core, hadamard', common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR, placedFieldR, offR, unitR, maskL,
    placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩ := X
  subst core
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := R) common periodic maskR placedMaskR S readMaskR
  obtain ⟨QL⟩ := G.nonempty_fineClassProjection CR FR hadamard M edge left right
  have wire := R.paid_neutralRightBankIdentity M (Fin.pos CR.anchor.val) power hadamard
  obtain ⟨Xe, hXe⟩ := exists_fourCycleExchange QL FR hadamard M power edge wire
  rw [← hXe]
  exact ⟨Xe.placement, Xe.scale, Xe.scaleLive, Xe.read⟩

end Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (cR1 cRv : ChargedBase S) (fR : FineBase S)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V cR1.car)
  (pRv : CPass O.res V cRv.car) (pDR : CPass O.res V fR.car) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

section Members

variable (D period) in
/-- The word of `A_R`: one right pin at the current of grade zero. -/
abbrev rightWord0 : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  .letter (true, baseCurrent D period true 0)

variable (D period) in
/-- The currents of the zero right word are zero. -/
theorem rightWord0_currents :
    currents (rightWord0 D period) = (0 : Fin 1 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
  funext i
  show ((0 : ZMod (FramedCyclicPresentation.localPalette D period).leftOrder),
    -((0 : ℕ) : ZMod (FramedCyclicPresentation.localPalette D period).rightOrder)) = 0
  rw [Nat.cast_zero, neg_zero]
  rfl

include xfer in
/-- **The self-passage `R_L` of `D_L` is a member** at the fine charts (Lemma 15.16): the exchange of the
left fine strand of the fine family, transferred to the local palette. -/
theorem leftRL_mem :
    (M.family.exchange false false).exchange ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (leftHostAL M).word))
      (Fin.append (shores (leftHostAL M).word) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)) := by
  have hm : (M.family.exchange false false).exchange ∈ M.X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => M.family.shore false) (fun _ : Fin 1 => M.family.shore false))
      (Fin.append (fun _ : Fin 1 => M.family.shore false) (fun _ : Fin 1 => M.family.shore false)) 0 0
      (orderedProductChart (M.family.chart false) (M.family.chart false))
      (orderedProductChart (M.family.chart false) (M.family.chart false)) :=
    ⟨(M.family.exchange false false).placement, (M.family.exchange false false).scale,
      (M.family.exchange false false).scaleLive, (M.family.exchange false false).read⟩
  generalize (M.family.exchange false false).exchange = E at hm ⊢
  rw [M.family_chart, M.family_shore] at hm
  have hl := fineToLocal_zero xfer hm
  have hc2 : Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [leftHostAL_currents M]
    exact append_zero_currents' 1 1
  rw [hc2]
  exact hl

include xfer in
/-- **The four-cycle `S : D_L ⊗ A_R → A_R ⊗ D_L` is a member** at the fine chart of `D_L` and the pin of `A_R`
(Lemma 15.16). -/
theorem leftFourCycle_mem :
    fourCycleS S.charts.right S.charts.rightForm M.hadamard ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (rightWord0 D period)))
      (Fin.append (shores (rightWord0 D period)) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (rightWord0 D period)))
      (Fin.append (currents (rightWord0 D period)) (currents (leftHostAL M).word))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (rightWord0 D period)))
      (orderedProductChart (wordPinChart (rightWord0 D period))
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)) := by
  have hl := fineToLocal_zero xfer (fourCycle_fine_mem M.X S.charts.right S.charts.rightForm M.hadamard)
  have hc1 : Fin.append (currents (leftHostAL M).word) (currents (rightWord0 D period)) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [leftHostAL_currents M, rightWord0_currents D period]
    exact append_zero_currents' 1 1
  have hc2 : Fin.append (currents (rightWord0 D period)) (currents (leftHostAL M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [leftHostAL_currents M, rightWord0_currents D period]
    exact append_zero_currents' 1 1
  rw [hc1, hc2]
  exact hl

/-- The decoder output embedding of the false shore is the left colour embedding. -/
theorem decoderOutputEmbedding_false :
    (decoderOutputEmbedding (q := q) false : Fin q ↪ (Fin 1 → Fin q ⊕ Fin q)) = leftColourEmbedding q q :=
  Function.Embedding.ext fun _ => rfl

/-- The decoder output embedding of the true shore is the control embedding. -/
theorem decoderOutputEmbedding_true :
    (decoderOutputEmbedding (q := q) true : Fin q ↪ (Fin 1 → Fin q ⊕ Fin q)) = controlEmbedding q q :=
  Function.Embedding.ext fun _ => rfl

/-- The physical pin chart of a composite embedding is the reindexed pin chart. -/
theorem physicalPinChart_trans_equiv {A B Z : Type} [DecidableEq Z] (e : A ≃ B) (f : B ↪ Z) :
    physicalPinChart (e.toEmbedding.trans f) = (physicalPinChart f).submatrix id e := by
  ext z x
  simp only [physicalPinChart, Matrix.of_apply, Matrix.submatrix_apply, id, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]

/-- The pins of the host vector are the ordered pins of the two left letters, read in the reversed order. -/
theorem hostVectorNumbering_chart :
    physicalPinChart (FramedCyclicPresentation.hostVectorNumbering q) =
      (orderedProductChart (physicalPinChart (leftColourEmbedding q q))
        (physicalPinChart (leftColourEmbedding q q))).submatrix id (Equiv.prodComm (Fin q) (Fin q)) := by
  unfold FramedCyclicPresentation.hostVectorNumbering
  rw [physicalPinChart_trans_equiv, physicalPinChart_returnAppendPins, decoderOutputEmbedding_false]

include positive in
/-- **The full host chart restricted by the fine incidence is the chart `G_L`**, in the reversed order of the two
factors of `End V`. -/
theorem fullHostChart_mul_fine :
    projectionProductChart ((Real.sqrt (q : ℝ) : ℂ)) checkerboardRowProjection
        (checkerboardColumnProjection (core D.presentation)) *
      (fineIncidence S.charts.right ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
    (outerChartL (core D.presentation) (fineIncidence S.charts.right)).submatrix (Equiv.prodComm (Fin q) (Fin q))
      id := by
  have hq : (0 : ℝ) < q := by exact_mod_cast positive
  have hs : ((Real.sqrt (q : ℝ) : ℂ)) * ((Real.sqrt (q : ℝ) : ℂ)) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq.le, Complex.ofReal_natCast]
  have hs0 : ((Real.sqrt (q : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  have hscale : ((Real.sqrt (q : ℝ) : ℂ)) * (q : ℂ)⁻¹ = hadamardClassScale (Fin q) := by
    unfold hadamardClassScale
    rw [Fintype.card_fin, Complex.ofReal_inv, ← hs]
    field_simp
  ext ⟨x₁, x₂⟩ ⟨l, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [projectionProductChart, Matrix.of_apply, Matrix.vec_eq_uncurry, Function.uncurry_apply_pair,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id, outerChartL]
  rw [Finset.sum_eq_single x₂]
  · rw [Matrix.mul_apply, Finset.sum_eq_single x₂]
    · simp only [checkerboardRowProjection_apply, and_self, ite_true, one_mul, checkerboardColumnProjection,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply, Pi.star_apply, smul_eq_mul, Fintype.card_fin]
      rw [← hscale]
      simp only [core, Matrix.of_apply]
      ring
    · intro k _ hk
      simp [checkerboardRowProjection_apply, hk]
    · simp
  · intro a _ ha
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    · simp
    · intro k _
      simp [checkerboardRowProjection_apply, Ne.symm ha]
  · simp

include xfer positive roots in
/-- **The chart `G_L : D_L ⊗ A_R → V ⊗ Vᵛ` is a member** (Lemma 15.16, with `G_L` and `G_R` actual): the paid full host
chart restricted by the range projection of the fine incidence, read through the fine incidence. -/
theorem leftChart_mem :
    outerChartL (core D.presentation) (fineIncidence S.charts.right) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (rightWord0 D period)))
      (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (Fin.append (currents (leftHostAL M).word) (currents (rightWord0 D period)))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (rightWord0 D period)))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1)))) := by
  obtain ⟨root, hroot⟩ := roots q le_rfl
  have h₀ := C.paid_fullHostProductChart positive root hroot
  rw [decoderOutputEmbedding_false, decoderOutputEmbedding_true] at h₀
  have hP := (leftFine M xfer).proj_mem
  change fineIncidence S.charts.right * (fineIncidence S.charts.right)ᴴ ∈
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (leftHostAL M).word)
      (shores (leftHostAL M).word) (currents (leftHostAL M).word) (currents (leftHostAL M).word)
      (wordPinChart (leftHostAL M).word) (wordPinChart (leftHostAL M).word) at hP
  rw [leftHostAL_currents M] at hP
  have hW := one_mem_bank_pinChart (thetaData C positive) (rightWord0 D period) (Equiv.refl _)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id, rightWord0_currents D period] at hW
  have h₁ := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel hP hW
  have iso := orderedProductChart_isometry (physicalPinChart (leftColourEmbedding q q))
    (physicalPinChart (controlEmbedding q q)) (physicalPinChart_isometry _) (physicalPinChart_isometry _)
  have h₂ := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert iso; all_goals rfl) h₁ h₀
  have h₃ := ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rechart
    (orderedProductChart (physicalPinChart (leftColourEmbedding q q)) (physicalPinChart (controlEmbedding q q)))
    (physicalPinChart (FramedCyclicPresentation.hostVectorNumbering q))
    (fineIncidence S.charts.right ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) 1
    (projectionProductChart ((Real.sqrt (q : ℝ) : ℂ)) checkerboardRowProjection
        (checkerboardColumnProjection (core D.presentation)) *
      (fineIncidence S.charts.right ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))).mpr (by
    rw [Matrix.one_mul, Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact h₂)
  rw [orderedProductChart_mul_kronecker] at h₃
  simp only [Matrix.mul_one] at h₃
  have e : physicalPinChart (FramedCyclicPresentation.hostVectorNumbering q) *
      (projectionProductChart ((Real.sqrt (q : ℝ) : ℂ)) checkerboardRowProjection
          (checkerboardColumnProjection (core D.presentation)) *
        (fineIncidence S.charts.right ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      orderedProductChart (physicalPinChart (leftColourEmbedding q q)) (physicalPinChart (leftColourEmbedding q q)) *
        outerChartL (core D.presentation) (fineIncidence S.charts.right) := by
    rw [hostVectorNumbering_chart, fullHostChart_mul_fine (S := S) positive, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
  have h₄ := currentCodeMapBank_congr_out _ h₃ e
  refine currentCodeMapBank_retarget _ h₄ ?_ ?_
  · intro i
    fin_cases i
    · change ((baseCurrent D period false 0) - (0 : (FramedCyclicPresentation.localPalette D period).PortCurrent)).1 = 0
      simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge]
    · change ((baseCurrent D period true 0) - (0 : (FramedCyclicPresentation.localPalette D period).PortCurrent)).2 = 0
      simp [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge]
  · intro i
    fin_cases i
    · change ((1 : (FramedCyclicPresentation.localPalette D period).PortCurrent) -
        baseCurrent D period false 1).1 = 0
      simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge]
    · change ((-1 : (FramedCyclicPresentation.localPalette D period).PortCurrent) -
        baseCurrent D period false (period - 1)).1 = 0
      rw [baseCurrent_left_pred_neg]
      simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge]

end Members

section HostBase

variable {M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}

/-- **The opened self-passage `F(R_L)` is actual.** -/
theorem JointBase.rangeActual_openedRL (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (tensorOpened O.res hV hp M.RL_hom pDL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) pDL pDL
        (passesCarrier_tensor O.res hV hp _ _ pDL pDL)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false)))
    (v := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) M.RL_hom (leftRL_mem M xfer)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr false) (b := Sum.inr false)
    (c := Sum.inr false) (d := Sum.inr false) M.RL_hom).symm h

/-- **The opened four-cycle `F(S)` is actual.** -/
theorem JointBase.rangeActual_openedS (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))) (rangeBase _ (.letter (Sum.inr false))))
      (tensorOpened O.res hV hp M.fourCycle_hom pDL pAR (passesCarrier_tensor O.res hV hp _ _ pDL pAR) pAR pDL
        (passesCarrier_tensor O.res hV hp _ _ pAR pDL)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inl ShoreCharged.AR)))
    (v := .tensor (.letter (Sum.inl ShoreCharged.AR)) (.letter (Sum.inr false))) M.fourCycle_hom
    (leftFourCycle_mem M xfer)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr false) (b := Sum.inl ShoreCharged.AR)
    (c := Sum.inl ShoreCharged.AR) (d := Sum.inr false) M.fourCycle_hom).symm h

/-- **The adjoint opened chart `F(G_L)^*` read through the tensor comparisons is actual** (Lemma 15.16). -/
theorem JointBase.rangeActual_chartAdj (hb : JointBase M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots act) :
    RangeActual act
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))))
      (((carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫
        BimCat.adj (carrierHom O.res hV hp M.chart_hom (passesCarrier_tensor O.res hV hp _ _ pDL pAR)
          (passesCarrier_tensor O.res hV hp _ _ pL1 pLv))) ≫
        (carrierTensorIso O.res M.DL M.AR hV hp pDL pAR (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).inv) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := hb.wordHom (u := .tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))
    (v := .tensor (.letter (Sum.inr false)) (.letter (Sum.inl ShoreCharged.AR))) M.chart_hom.adjoint
    (local_adjoint C conj keep (leftChart_mem M xfer positive roots))
  have hadj : BimCat.adj (carrierHom O.res hV hp M.chart_hom (passesCarrier_tensor O.res hV hp _ _ pDL pAR)
      (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)) =
      carrierHom O.res hV hp M.chart_hom.adjoint (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)
        (passesCarrier_tensor O.res hV hp _ _ pDL pAR) :=
    adj_carrierHom O.res hV hp M.chart_hom _ _
  have e1 : ((carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫
        BimCat.adj (carrierHom O.res hV hp M.chart_hom (passesCarrier_tensor O.res hV hp _ _ pDL pAR)
          (passesCarrier_tensor O.res hV hp _ _ pL1 pLv))) ≫
        (carrierTensorIso O.res M.DL M.AR hV hp pDL pAR (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).inv =
      (carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫
        carrierHom O.res hV hp M.chart_hom.adjoint (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)
          (passesCarrier_tensor O.res hV hp _ _ pDL pAR) ≫
        (carrierTensorIso O.res M.DL M.AR hV hp pDL pAR (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).inv := by
    rw [Category.assoc, hadj]
  exact baseHom_mem_of_eq _ (e1.trans (jointMap_letters_letters M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    (a := Sum.inl ShoreCharged.V) (b := Sum.inl ShoreCharged.Vd) (c := Sum.inr false)
    (d := Sum.inl ShoreCharged.AR) M.chart_hom.adjoint).symm) h


end HostBase

section Host

/-- openedRL at the joint actual class. -/
theorem rangeActual_openedRL :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (tensorOpened O.res hV hp M.RL_hom pDL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) pDL pDL
        (passesCarrier_tensor O.res hV hp _ _ pDL pDL)) :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_openedRL

/-- openedS at the joint actual class. -/
theorem rangeActual_openedS :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))) (rangeBase _ (.letter (Sum.inr false))))
      (tensorOpened O.res hV hp M.fourCycle_hom pDL pAR (passesCarrier_tensor O.res hV hp _ _ pDL pAR) pAR pDL
        (passesCarrier_tensor O.res hV hp _ _ pAR pDL)) :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_openedS

/-- chartAdj at the joint actual class. -/
theorem rangeActual_chartAdj :
    RangeActual (jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR C positive conj keep roots finite)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inl ShoreCharged.V))) (rangeBase _ (.letter (Sum.inl ShoreCharged.Vd))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inl ShoreCharged.AR))))
      (((carrierTensorIso O.res M.L1 M.Lv hV hp pL1 pLv (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)).hom ≫
        BimCat.adj (carrierHom O.res hV hp M.chart_hom (passesCarrier_tensor O.res hV hp _ _ pDL pAR)
          (passesCarrier_tensor O.res hV hp _ _ pL1 pLv))) ≫
        (carrierTensorIso O.res M.DL M.AR hV hp pDL pAR (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).inv) :=
  (jointBase_jointAct M xfer cR1 cRv fR O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_chartAdj
end Host

end SymPlGH.Evaluation.Odd.Record
