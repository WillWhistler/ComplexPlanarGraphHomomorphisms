module

public import SymPlGH.Paper.Section15StepsListBanksCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.36 (7e): the passage `c_𝒱` through `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y` is realisable

* `checkerboardSourceCrossing_mate`, `mate_transport_diagonal`, `cornerPass_eq_mate`: the four-cycle of a matrix is
  its own mate, so the passage `c` through the corner wire, the charged fine crossing at the conjugate field, is the
  mate of the charged fine crossing at the field (the masked passage of 06 Q175(b)), and the mate of `c` is the
  masked passage.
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

/-! ### The corner passage is a mate -/

section Mates

variable {C : Type} [Fintype C] [DecidableEq C]

/-- **The four-cycle of a matrix is its own mate.** -/
theorem checkerboardSourceCrossing_mate (H : Matrix C C ℂ) :
    checkerboardMatePassage (checkerboardSourceCrossing H) = checkerboardSourceCrossing H := by
  ext ⟨x, z⟩ ⟨y, b⟩
  simp only [checkerboardMatePassage, passageBlock, checkerboardSourceCrossing, Matrix.of_apply,
    checkerboardEncoderPhase_apply, star_mul', star_star]
  ring

/-- **The mate of a transport by a diagonal of a self-mate passage** is the transport by the conjugate
diagonal. -/
theorem mate_transport_diagonal (X : Matrix (C × C) (C × C) ℂ) (hX : checkerboardMatePassage X = X)
    (w : C → ℂ) :
    checkerboardMatePassage (transportCodePassage (Matrix.diagonal w) X) =
      transportCodePassage (Matrix.diagonal (star w)) X := by
  ext ⟨x, z⟩ ⟨y, b⟩
  have e := congrFun (congrFun hX (x, z)) (y, b)
  simp only [checkerboardMatePassage, passageBlock, Matrix.of_apply] at e
  simp only [checkerboardMatePassage, passageBlock, transportCodePassage, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Pi.star_apply, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_zero]
  rw [← e, star_star]
  ring

end Mates

/-! ### The masked passage and the corner passage at the local palette -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "sL" n => shores (leftWord D period n)
local notation "cL" n => currents (leftWord D period n)

/-- **The corner passage is the mate of the masked passage.** -/
theorem cornerPass_eq_mate :
    Corner.cornerPass M = checkerboardMatePassage (S.charts.rightForm.chargedFineCrossing M.fieldRef) := by
  unfold Corner.cornerPass MaskedDoubleHadamardForm.chargedFineCrossing
  rw [mate_transport_diagonal _ (checkerboardSourceCrossing_mate _)]

/-- The chart of the fine classes of rows `D_L` at the local palette: the pin of `A_L` and the fine incidence. -/
abbrev dChart := wordPinChart (leftHostAL M).word * fineIncidence S.charts.right

theorem d_iso : (dChart M)ᴴ * dChart M = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wordPinChart _)ᴴ, wordPinChart_iso,
    Matrix.one_mul, fineIncidence_isometry]

/-- The masked right chart `K E` of the corner wire before the edge: the right pin and the reference mask. -/
abbrev maskChart := physicalPinChart (FieldReaderCycle.controlEmbedding q q) * S.charts.right.referenceMaskInclusion

/-- The current of the right letter carrying the flat field, and of its conjugate. -/
abbrev fieldUp : (LP).PortCurrent := (0, 1)

theorem fieldCurrent_snd : (M.X.placedFieldR.gadget.portCurrent 0).2 = 1 := by
  have h := M.X.placedFieldR.compensated
  rw [ResidueBoundaryGadget.unaryCurrent_right] at h
  exact neg_injective h

include xfer in
/-- **The masked passage is a member of the local palette** (06 Q175(b)), its right leg at the current `(0, 1)`. -/
theorem maskedPassage_local :
    S.charts.rightForm.chargedFineCrossing M.fieldRef ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (fun _ : Fin 1 => true))
      (Fin.append (fun _ : Fin 1 => true) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (fun _ : Fin 1 => fieldUp))
      (Fin.append (fun _ : Fin 1 => fieldUp) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) (maskChart (S := S))) (orderedProductChart (maskChart (S := S)) (dChart M)) := by
  have h := xfer (M.X.maskedPassage S.charts.right S.charts.rightForm).2.2.2
  refine currentCodeMapBank_retarget _ h ?_ ?_
  · intro i
    fin_cases i
    · change ((baseCurrent D period false 0) - reduceCurrent (LP) hl hr 0).1 = 0
      simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, reduceCurrent]
    · change ((fieldUp : (LP).PortCurrent) -
        reduceCurrent (LP) hl hr (M.X.placedFieldR.gadget.portCurrent 0)).2 = 0
      simp only [reduceCurrent, Prod.snd_sub, fieldCurrent_snd M, map_one, sub_self]
  · intro i
    fin_cases i
    · change (reduceCurrent (LP) hl hr (M.X.placedFieldR.gadget.portCurrent 0) -
        (fieldUp : (LP).PortCurrent)).2 = 0
      simp only [reduceCurrent, Prod.snd_sub, fieldCurrent_snd M, map_one, sub_self]
    · change (reduceCurrent (LP) hl hr 0 - baseCurrent D period false 0).1 = 0
      simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, reduceCurrent]

theorem d_real : (dChart M).map star = dChart M :=
  SymmetricCycleRead.finePhysicalChart_real S.charts.right (FieldReaderCycle.leftColourEmbedding q q)

theorem mask_real : (maskChart (S := S)).map star = maskChart (S := S) := by
  ext x i
  simp only [maskChart, Matrix.map_apply, Matrix.mul_apply, physicalPinChart,
    MaskedHadamardClassNumbering.referenceMaskInclusion, Matrix.of_apply, star_sum, star_mul',
    apply_ite star, star_one, star_zero]

include xfer in
/-- **The corner passage `c` is a member of the local palette**, at the masked right chart at the current
`(0, -1)`: the opposite turn of the masked passage. -/
theorem cornerPass_local :
    Corner.cornerPass M ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (fun _ : Fin 1 => true))
      (Fin.append (fun _ : Fin 1 => true) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (-fun _ : Fin 1 => fieldUp))
      (Fin.append (-fun _ : Fin 1 => fieldUp) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) (maskChart (S := S))) (orderedProductChart (maskChart (S := S)) (dChart M)) := by
  have h := maskedPassage_local M xfer
  rw [leftHostAL_currents M] at h ⊢
  have o := (LP).currentCodeMapBank_oppositeOneSiteProbe (d_real M) h
  rw [mask_real] at o
  rw [cornerPass_eq_mate]
  refine Set.mem_of_eq_of_mem ?_ o
  ext ⟨i, a⟩ ⟨b, j⟩
  rfl

/-- The source turn `H` as a matrix of the local palette. -/
abbrev turnMat : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun y x => D.presentation.field.complexEmbedding (D.presentation.block y x)

theorem core_eq_turnMat : core D.presentation = turnMat (D := D) := rfl

/-- **The masked source is the source turn on the reference mask**, scaled by `1/√q`. -/
theorem maskedSource_eq_turn :
    S.charts.right.maskedSource = hadamardClassScale (Fin q) • (turnMat (D := D) * S.charts.right.referenceMaskInclusion) := by
  ext y s
  simp only [MaskedHadamardClassNumbering.maskedSource, MaskedDoubleHadamardForm.normalizedSource,
    Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    MaskedHadamardClassNumbering.referenceMaskInclusion_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The right letter of current `(0, -1)`. -/
abbrev rightDown : Word (Letter (FramedCyclicPresentation.localPalette D period)) := .letter (true, -fieldUp)

/-- **The source turn from the right letter of current `-1` to `V` is a member.** -/
theorem sourceTurnV_mem :
    turnMat (D := D) ∈ (LP).currentCodeMapBank (shores (rightDown (D := D) (period := period)))
      (sL 1) (currents (rightDown (D := D) (period := period))) (cL 1)
      (wordPinChart (rightDown (D := D) (period := period))) (legChart D period 1) :=
  sourceTurn_mem_pin (R := LP) (u := -fieldUp) (o := baseCurrent D period false 1) (by simp)
    (by simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge])

/-- The chart of the corner wire `Y ⊆ V`: the pin of `V` and the masked source `U_m`. -/
abbrev yChart := legChart D period 1 * S.charts.right.maskedSource

include M in
theorem y_iso : (yChart (D := D) (period := period) (S := S))ᴴ * yChart (D := D) (period := period) (S := S) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (legChart D period 1)ᴴ, leg_iso,
    Matrix.one_mul, S.charts.right.maskedSource_isometry M.hadamard]

include xfer conj keep in
/-- **The passage `c` of the fine classes of rows through the corner wire `Y ⊆ V` is a member** (Lemma 15.32):
the corner passage at the masked right chart, carried to `V` by the source turn. -/
theorem cornerPass_mem :
    Corner.cornerPass M ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (sL 1)) (Fin.append (sL 1) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (cL 1)) (Fin.append (cL 1) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) (yChart (D := D) (period := period) (S := S)))
      (orderedProductChart (yChart (D := D) (period := period) (S := S)) (dChart M)) := by
  set E := S.charts.right.referenceMaskInclusion
  set H := turnMat (D := D)
  set W := wordPinChart (rightDown (D := D) (period := period))
  have c0 : Corner.cornerPass M ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (rightDown (D := D) (period := period))))
      (Fin.append (shores (rightDown (D := D) (period := period))) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (rightDown (D := D) (period := period))))
      (Fin.append (currents (rightDown (D := D) (period := period))) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M * (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) (W * E))
      (orderedProductChart (W * E) (dChart M * (1 : Matrix pair.rightSupport pair.rightSupport ℂ))) := by
    rw [Matrix.mul_one]
    exact cornerPass_local M xfer
  rw [← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker] at c0
  have cE := ((LP).currentCodeMapBank_rechart _ _ _ _ _).mp c0
  have wD := leftFine_wire M xfer
  have inT := (LP).currentCodeMapBank_parallel wD (local_adjoint C conj keep (sourceTurnV_mem (D := D) (period := period)))
  have outT := (LP).currentCodeMapBank_parallel (sourceTurnV_mem (D := D) (period := period)) wD
  have isoW : Wᴴ * W = 1 := wordPinChart_iso _
  have a := (LP).currentCodeMapBank_series (B := orderedProductChart (dChart M) W)
    (by convert orderedProductChart_isometry _ _ (d_iso M) isoW) inT cE
  have b := (LP).currentCodeMapBank_series (B := orderedProductChart W (dChart M))
    (by convert orderedProductChart_isometry _ _ isoW (d_iso M)) a outT
  have hq : q ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos (Classical.arbitrary pair.rightSupport).1)
  have scaled := ratio_smul_mem_bank b (n := 1) (d := q) one_ne_zero hq
  have target : (S.charts.right.maskedSource ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
      Corner.cornerPass M * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ S.charts.right.maskedSource)ᴴ =
      ((1 : ℕ) / (q : ℂ)) • ((H ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        ((E ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * Corner.cornerPass M *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ E)ᴴ *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Hᴴ))) := by
    have hs : hadamardClassScale (Fin q) * hadamardClassScale (Fin q) = (1 : ℕ) / (q : ℂ) := by
      rw [hadamardClassScale_mul_self, Fintype.card_fin, Nat.cast_one, one_div]
    have hL : (S.charts.right.maskedSource ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) =
        hadamardClassScale (Fin q) • ((H ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          (E ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ))) := by
      rw [maskedSource_eq_turn, Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hR : ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ S.charts.right.maskedSource)ᴴ =
        hadamardClassScale (Fin q) • (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ E)ᴴ *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Hᴴ)) := by
      calc ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ S.charts.right.maskedSource)ᴴ
          = (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (S.charts.right.maskedSource)ᴴ := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        _ = (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (hadamardClassScale (Fin q) • (Eᴴ * Hᴴ)) := by
            rw [maskedSource_eq_turn, Matrix.conjTranspose_smul, hadamardClassScale_adjoint, Matrix.conjTranspose_mul]
        _ = hadamardClassScale (Fin q) • (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Eᴴ) *
              ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Hᴴ)) := by
            rw [Matrix.kronecker_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = _ := by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [hL, hR]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, Matrix.mul_assoc]
  rw [← target] at scaled
  rw [← Matrix.mul_one (dChart M), ← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker]
  exact ((LP).currentCodeMapBank_rechart _ _ _ _ _).mpr scaled

/-- **The mate of the corner passage is the masked passage.** -/
theorem stepsMate_cornerPass :
    SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPass M) = S.charts.rightForm.chargedFineCrossing M.fieldRef := by
  have herm := (Corner.cornerPass_laws M).1.hermitian
  have e : SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPass M) = checkerboardMatePassage (Corner.cornerPass M) := by
    ext ⟨x, a⟩ ⟨b, y⟩
    have h := congrFun (congrFun (herm b a).eq y) x
    simp only [Matrix.conjTranspose_apply, passageBlock] at h
    simp only [SymPlGH.Paper.StepsDualYB.mate, Matrix.of_apply, Matrix.conjTranspose_apply, checkerboardMatePassage,
      passageBlock]
    exact h
  rw [e, cornerPass_eq_mate, checkerboardMatePassage_mate]

/-- The conjugate source turn. -/
abbrev turnBar : Matrix (Fin q) (Fin q) ℂ := (turnMat (D := D)).map star

/-- The right letter of current `(0, 1)`. -/
abbrev rightUp : Word (Letter (FramedCyclicPresentation.localPalette D period)) := .letter (true, fieldUp)

include conj keep in
/-- **The conjugate source turn from the right letter of current `1` to `Vᵛ` is a member.** -/
theorem turnBar_mem (Cy : FramedCyclicPresentation D period) :
    turnBar (D := D) ∈ (LP).currentCodeMapBank (shores (rightUp (D := D) (period := period)))
      (sL (period - 1)) (currents (rightUp (D := D) (period := period))) (cL (period - 1))
      (wordPinChart (rightUp (D := D) (period := period))) (legChart D period (period - 1)) := by
  obtain ⟨Mi⟩ := exists_localComplexMirror Cy
  have h := (LP).currentCodeMapBank_conjugate Mi.placement conj keep Mi.edge Mi.left Mi.right
    (sourceTurnV_mem (D := D) (period := period))
  have hc1 : -(currents (rightDown (D := D) (period := period))) = currents (rightUp (D := D) (period := period)) := by
    funext j
    exact neg_neg _
  have hc2 : -(cL 1) = cL (period - 1) := by
    funext j
    exact (baseCurrent_left_pred_neg D period).symm
  have hw1 : (wordPinChart (rightDown (D := D) (period := period))).map (starRingEnd ℂ) =
      wordPinChart (rightUp (D := D) (period := period)) := by
    ext z y
    simp [wordPinChart, physicalPinChart, apply_ite (starRingEnd ℂ)]
    rfl
  have hw2 : (legChart D period 1).map (starRingEnd ℂ) = legChart D period (period - 1) := by
    ext z y
    simp [legChart, wordPinChart, physicalPinChart, apply_ite (starRingEnd ℂ)]
    rfl
  rw [hc1, hc2, hw1, hw2] at h
  exact h

include xfer conj keep in
/-- **A passage of the fine classes of rows through the masked right letter, carried by a turn `T` to a left
letter**: if `c` is a member at the masked right chart `W E` and `T` a member from the right letter to the left
letter, then `c` is a member at the chart `L U` of the left letter, for `U = (1/√q) T E`. -/
theorem bank_turnTransport (cw cv : (LP).PortCurrent) (T : Matrix (Fin q) (Fin q) ℂ)
    (hT : T ∈ (LP).currentCodeMapBank (shores (.letter (true, cw) : Word (Letter LP)))
      (shores (.letter (false, cv) : Word (Letter LP))) (currents (.letter (true, cw) : Word (Letter LP)))
      (currents (.letter (false, cv) : Word (Letter LP))) (wordPinChart (.letter (true, cw) : Word (Letter LP)))
      (wordPinChart (.letter (false, cv) : Word (Letter LP))))
    (c : Matrix (pair.rightSupport × pair.rightSupport) (pair.rightSupport × pair.rightSupport) ℂ)
    (hc : c ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (.letter (true, cw) : Word (Letter LP))))
      (Fin.append (shores (.letter (true, cw) : Word (Letter LP))) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (.letter (true, cw) : Word (Letter LP))))
      (Fin.append (currents (.letter (true, cw) : Word (Letter LP))) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) (wordPinChart (.letter (true, cw) : Word (Letter LP)) *
        S.charts.right.referenceMaskInclusion))
      (orderedProductChart (wordPinChart (.letter (true, cw) : Word (Letter LP)) *
        S.charts.right.referenceMaskInclusion) (dChart M)))
    (U : Matrix (Fin q) pair.rightSupport ℂ)
    (hU : U = hadamardClassScale (Fin q) • (T * S.charts.right.referenceMaskInclusion)) :
    c ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (.letter (false, cv) : Word (Letter LP))))
      (Fin.append (shores (.letter (false, cv) : Word (Letter LP))) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (.letter (false, cv) : Word (Letter LP))))
      (Fin.append (currents (.letter (false, cv) : Word (Letter LP))) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) (wordPinChart (.letter (false, cv) : Word (Letter LP)) * U))
      (orderedProductChart (wordPinChart (.letter (false, cv) : Word (Letter LP)) * U) (dChart M)) := by
  set E := S.charts.right.referenceMaskInclusion
  set W := wordPinChart (.letter (true, cw) : Word (Letter LP))
  set L := wordPinChart (.letter (false, cv) : Word (Letter LP))
  have c0 : c ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (.letter (true, cw) : Word (Letter LP))))
      (Fin.append (shores (.letter (true, cw) : Word (Letter LP))) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (.letter (true, cw) : Word (Letter LP))))
      (Fin.append (currents (.letter (true, cw) : Word (Letter LP))) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M * (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) (W * E))
      (orderedProductChart (W * E) (dChart M * (1 : Matrix pair.rightSupport pair.rightSupport ℂ))) := by
    rw [Matrix.mul_one]
    exact hc
  rw [← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker] at c0
  have cE := ((LP).currentCodeMapBank_rechart _ _ _ _ _).mp c0
  have wD := leftFine_wire M xfer
  have inT := (LP).currentCodeMapBank_parallel wD (local_adjoint C conj keep hT)
  have outT := (LP).currentCodeMapBank_parallel hT wD
  have isoW : Wᴴ * W = 1 := wordPinChart_iso _
  have a := (LP).currentCodeMapBank_series (B := orderedProductChart (dChart M) W)
    (by convert orderedProductChart_isometry _ _ (d_iso M) isoW) inT cE
  have b := (LP).currentCodeMapBank_series (B := orderedProductChart W (dChart M))
    (by convert orderedProductChart_isometry _ _ isoW (d_iso M)) a outT
  have hq : q ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos (Classical.arbitrary pair.rightSupport).1)
  have scaled := ratio_smul_mem_bank b (n := 1) (d := q) one_ne_zero hq
  have target : (U ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * c *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ U)ᴴ =
      ((1 : ℕ) / (q : ℂ)) • ((T ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        ((E ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * c *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ E)ᴴ *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Tᴴ))) := by
    have hs : hadamardClassScale (Fin q) * hadamardClassScale (Fin q) = (1 : ℕ) / (q : ℂ) := by
      rw [hadamardClassScale_mul_self, Fintype.card_fin, Nat.cast_one, one_div]
    have hL : (U ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) =
        hadamardClassScale (Fin q) • ((T ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          (E ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ))) := by
      rw [hU, Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hR : ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ U)ᴴ =
        hadamardClassScale (Fin q) • (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ E)ᴴ *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Tᴴ)) := by
      calc ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ U)ᴴ
          = (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Uᴴ := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        _ = (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (hadamardClassScale (Fin q) • (Eᴴ * Tᴴ)) := by
            rw [hU, Matrix.conjTranspose_smul, hadamardClassScale_adjoint, Matrix.conjTranspose_mul]
        _ = hadamardClassScale (Fin q) • (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Eᴴ) *
              ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ Tᴴ)) := by
            rw [Matrix.kronecker_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = _ := by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [hL, hR]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, Matrix.mul_assoc]
  rw [← target] at scaled
  rw [← Matrix.mul_one (dChart M), ← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker]
  exact ((LP).currentCodeMapBank_rechart _ _ _ _ _).mpr scaled

/-- The chart of the dual corner wire `Ȳ ⊆ Vᵛ`: the pin of `Vᵛ` and the conjugate masked source. -/
abbrev yBarChart := legChart D period (period - 1) * S.charts.right.maskedSource.map star

include M in
theorem yBar_iso :
    (yBarChart (D := D) (period := period) (S := S))ᴴ * yBarChart (D := D) (period := period) (S := S) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (legChart D period (period - 1))ᴴ, leg_iso,
    Matrix.one_mul, conjugateChart_isometry _ (S.charts.right.maskedSource_isometry M.hadamard)]

theorem maskedSourceBar_eq_turn :
    S.charts.right.maskedSource.map star =
      hadamardClassScale (Fin q) • (turnBar (D := D) * S.charts.right.referenceMaskInclusion) := by
  rw [maskedSource_eq_turn]
  ext y s
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, star_mul', star_sum,
    hadamardClassScale_adjoint, MaskedHadamardClassNumbering.referenceMaskInclusion_apply, apply_ite star,
    star_one, star_zero]

include xfer conj keep in
/-- **The passage `c̄` of the fine classes of rows through the dual corner wire `Ȳ ⊆ Vᵛ` is a member**: the masked
passage carried to `Vᵛ` by the conjugate source turn. -/
theorem mateCornerPass_mem :
    SymPlGH.Paper.StepsDualYB.mate (Corner.cornerPass M) ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (sL (period - 1)))
      (Fin.append (sL (period - 1)) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (cL (period - 1)))
      (Fin.append (cL (period - 1)) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) (yBarChart (D := D) (period := period) (S := S)))
      (orderedProductChart (yBarChart (D := D) (period := period) (S := S)) (dChart M)) := by
  rw [stepsMate_cornerPass]
  exact bank_turnTransport M xfer conj keep fieldUp (baseCurrent D period false (period - 1)) (turnBar (D := D))
    (turnBar_mem conj keep C) _ (maskedPassage_local M xfer) _ maskedSourceBar_eq_turn

/-- The chart of the host `Z ⊆ V ⊗ Vᵛ`: the pins of `V Vᵛ` and the chart `G_L`. -/
abbrev zChart := orderedProductChart (legChart D period 1) (legChart D period (period - 1)) *
  Corner.hostZChart S.charts

include M in
theorem z_iso : (zChart (D := D) (period := period) (S := S))ᴴ * zChart (D := D) (period := period) (S := S) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (orderedProductChart _ _)ᴴ,
    orderedProductChart_isometry _ _ (leg_iso D period 1) (leg_iso D period (period - 1)), Matrix.one_mul]
  exact M.chart_iso

theorem ar_iso : (wordPinChart (rightWord0 D period))ᴴ * wordPinChart (rightWord0 D period) = 1 :=
  wordPinChart_iso _

theorem ar_wire (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ (LP).currentCodeMapBank (shores (rightWord0 D period))
      (shores (rightWord0 D period)) (currents (rightWord0 D period)) (currents (rightWord0 D period))
      (wordPinChart (rightWord0 D period)) (wordPinChart (rightWord0 D period)) := by
  have h := one_mem_bank_pinChart (thetaData Cy positive) (rightWord0 D period) (Equiv.refl _)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id] at h
  exact h

include xfer conj keep roots in
/-- **The passage `c_Z = (1 ⊗ S)(σ ⊗ 1)` of the fine classes of rows through the host is a member** (Lemma 15.35):
the self-passage `R_L` and the four-cycle `S`, carried to `V Vᵛ` by the chart `G_L`. -/
theorem hostZPass_mem (positive : 0 < q) :
    Corner.hostZPass M ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (Fin.append (sL 1) (sL (period - 1))))
      (Fin.append (Fin.append (sL 1) (sL (period - 1))) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (Fin.append (cL 1) (cL (period - 1))))
      (Fin.append (Fin.append (cL 1) (cL (period - 1))) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) (zChart (D := D) (period := period) (S := S)))
      (orderedProductChart (zChart (D := D) (period := period) (S := S)) (dChart M)) := by
  have wD := leftFine_wire M xfer
  have hZ := (LP).currentCodeMapBank_successiveCarrierPassage (d_iso M) (d_iso M) ar_iso (leftRL_mem M xfer)
    (leftFourCycle_mem M xfer) wD (ar_wire C positive)
  rw [← Corner.hostPass_eq_successive] at hZ
  have G := leftChart_mem M xfer positive roots
  have inT := (LP).currentCodeMapBank_parallel wD (local_adjoint C conj keep G)
  have outT := (LP).currentCodeMapBank_parallel G wD
  have isoDA := orderedProductChart_isometry _ _ (d_iso M) (ar_iso (D := D) (period := period))
  have a := (LP).currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ (d_iso M) isoDA) inT hZ
  have b := (LP).currentCodeMapBank_series (by convert orderedProductChart_isometry _ _ isoDA (d_iso M)) a outT
  rw [← Matrix.mul_one (dChart M), ← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker]
  refine ((LP).currentCodeMapBank_rechart _ _ _ _ _).mpr ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
  exact b

/-! ### The passage through `𝒱`, letter by letter -/

/-- **The passage of the list wire through `D_L` is the exchange.** -/
theorem list_exchange_eq (N : ℕ) :
    ((OF).framePassage M.DL (listR (N + 1)))ᴴ =
      coordinateCodeExchange (D := pair.rightSupport) (X := (OF).Tup (listR (N + 1))) := by
  have flip := cableBlocks_leftFlip (1 : Matrix pair.rightSupport pair.rightSupport ℂ)
    (fun i : Fin (N + 1) => M.DL.pass (listR (N + 1) i)) (fun i a b => by
      rw [Matrix.one_mul]
      change passageBlock (M.DL.pass true) a b = _
      rw [M.DL_true]
      exact coordinateCodeExchange_block a b)
  ext ⟨z, s⟩ ⟨s', z'⟩
  have h := congrFun (congrFun (flip z' z) s') s
  rw [Matrix.one_mul] at h
  change star (passageBlock ((OF).framePassage M.DL (listR (N + 1))) z' z s' s) = _
  rw [show passageBlock ((OF).framePassage M.DL (listR (N + 1))) z' z =
      SymPlGH.Evaluation.Odd.Opened.cableBlocks (fun i : Fin (N + 1) => M.DL.pass (listR (N + 1) i)) z' z from rfl, h]
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, id, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hz : z' = z
  · subst hz
    by_cases hs : s' = s
    · subst hs; simp
    · simp [hs, Ne.symm hs]
  · simp [hz, Ne.symm hz]

include xfer conj keep in
/-- **The exchange of the fine classes of rows and the list wire is a member.** -/
theorem list_exchange_mem (N : ℕ) :
    coordinateCodeExchange (D := pair.rightSupport) (X := (OF).Tup (listR (N + 1))) ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (listWord D period N)))
      (Fin.append (shores (listWord D period N)) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (listWord D period N)))
      (Fin.append (currents (listWord D period N)) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) (listChart M N)) (orderedProductChart (listChart M N) (dChart M)) := by
  have fp := list_framePassage_mem M xfer N M.DL (d_iso M) (leftFine_wire M xfer)
    (FineBase.pass_mem xfer (leftFine M xfer) true)
  rw [← list_exchange_eq M N]
  exact local_adjoint C conj keep fp

include xfer conj keep roots in
/-- The identity of the corner wire `Y` is a member at its chart. -/
theorem y_wire (positive : 0 < q) :
    (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ∈ (LP).currentCodeMapBank (sL 1) (sL 1) (cL 1) (cL 1)
      (yChart (D := D) (period := period) (S := S)) (yChart (D := D) (period := period) (S := S)) :=
  (LP).currentCodeMapBank_rangeWire (cornerZ_mem M xfer roots conj keep positive)

include xfer conj keep roots in
/-- The identity of the dual corner wire `Ȳ` is a member at its chart. -/
theorem yBar_wire (positive : 0 < q) :
    (1 : Matrix pair.rightSupport pair.rightSupport ℂ) ∈ (LP).currentCodeMapBank (sL (period - 1))
      (sL (period - 1)) (cL (period - 1)) (cL (period - 1))
      (yBarChart (D := D) (period := period) (S := S)) (yBarChart (D := D) (period := period) (S := S)) := by
  refine (LP).currentCodeMapBank_rangeWire ?_
  have e : S.charts.right.maskedSource.map star * (S.charts.right.maskedSource.map star)ᴴ =
      (Corner.cornerZ S.charts)ᵀ := by
    have hz := (Corner.cornerProj_block M).2.2.1
    ext i j
    have := congrFun (congrFun hz j) i
    simp only [Corner.cornerZ, Matrix.conjTranspose_apply, Matrix.mul_apply] at this
    simp only [Corner.cornerZ, Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_star]
    rw [← this]
    simp only [star_sum, star_mul', star_star]
  rw [e]
  exact cornerZT_mem M xfer roots conj keep positive

include xfer conj keep roots in
/-- The identity of the host `Z` is a member at its chart. -/
theorem z_wire (positive : 0 < q) :
    (1 : Matrix (pair.rightSupport × Fin q) (pair.rightSupport × Fin q) ℂ) ∈ (LP).currentCodeMapBank
      (Fin.append (sL 1) (sL (period - 1))) (Fin.append (sL 1) (sL (period - 1)))
      (Fin.append (cL 1) (cL (period - 1))) (Fin.append (cL 1) (cL (period - 1)))
      (zChart (D := D) (period := period) (S := S)) (zChart (D := D) (period := period) (S := S)) :=
  (LP).currentCodeMapBank_rangeWire (hostGG_mem M xfer roots conj keep positive)

variable (D period) in
/-- The shores of `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y`, letter by letter. -/
abbrev vShores (N : ℕ) := Fin.append (shores (listWord D period N))
  (Fin.append (sL (period - 1)) (Fin.append (Fin.append (sL 1) (sL (period - 1))) (sL 1)))

variable (D period) in
/-- The currents of `𝒱`, letter by letter. -/
abbrev vCurrents (N : ℕ) := Fin.append (currents (listWord D period N))
  (Fin.append (cL (period - 1)) (Fin.append (Fin.append (cL 1) (cL (period - 1))) (cL 1)))

/-- **The chart of `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y`, letter by letter**: the list wire, the dual corner wire, the host and
the corner wire. -/
abbrev vLetterChart (N : ℕ) := orderedProductChart (listChart M N)
  (orderedProductChart (yBarChart (D := D) (period := period) (S := S))
    (orderedProductChart (zChart (D := D) (period := period) (S := S)) (yChart (D := D) (period := period) (S := S))))

theorem vLetter_iso (N : ℕ) : (vLetterChart M N)ᴴ * vLetterChart M N = 1 :=
  orderedProductChart_isometry _ _ (list_iso M N) (orderedProductChart_isometry _ _ (yBar_iso M)
    (orderedProductChart_isometry _ _ (z_iso M) (y_iso M)))

include xfer conj keep roots in
/-- **The passage `c_𝒱` of the fine classes of rows through `𝒱 = p𝒩 ⊗ Ȳ ⊗ Z ⊗ Y` is a member** (Lemma 15.36):
the exchange with the list wire, then `c̄`, `c_Z` and `c`, letter by letter. -/
theorem transferAmbPass_mem (positive : 0 < q) (N : ℕ) :
    Corner.transferAmbPass M (N + 1) ∈ (LP).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (vShores D period N))
      (Fin.append (vShores D period N) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (vCurrents D period N))
      (Fin.append (vCurrents D period N) (currents (leftHostAL M).word))
      (orderedProductChart (dChart M) (vLetterChart M N)) (orderedProductChart (vLetterChart M N) (dChart M)) := by
  have inner := (LP).currentCodeMapBank_successiveCarrierPassage (d_iso M) (z_iso M) (y_iso M)
    (hostZPass_mem M xfer roots conj keep positive) (cornerPass_mem M xfer conj keep)
    (z_wire M xfer roots conj keep positive) (y_wire M xfer roots conj keep positive)
  have wZY := (LP).currentCodeMapBank_parallel (z_wire M xfer roots conj keep positive)
    (y_wire M xfer roots conj keep positive)
  rw [Matrix.one_kronecker_one] at wZY
  have tail := (LP).currentCodeMapBank_successiveCarrierPassage (d_iso M) (yBar_iso M)
    (orderedProductChart_isometry _ _ (z_iso M) (y_iso M)) (mateCornerPass_mem M xfer conj keep) inner
    (yBar_wire M xfer roots conj keep positive) wZY
  have wT := (LP).currentCodeMapBank_parallel (yBar_wire M xfer roots conj keep positive) wZY
  rw [Matrix.one_kronecker_one] at wT
  exact (LP).currentCodeMapBank_successiveCarrierPassage (d_iso M) (list_iso M N)
    (orderedProductChart_isometry _ _ (yBar_iso M) (orderedProductChart_isometry _ _ (z_iso M) (y_iso M)))
    (list_exchange_mem M xfer conj keep N) tail (list_wire M xfer N) wT

/-! ### The projection `Q_ι` letter by letter, and the finite-type input of Lemma 13.3 -/

section Recast

variable {l r : ℕ} {Pq : Presentation l r}

theorem orderedProductChart_submatrix_cast_right {n m m' : ℕ} {I J : Type}
    (A : Matrix (Fin n → Fin l ⊕ Fin r) I ℂ) (B : Matrix (Fin m → Fin l ⊕ Fin r) J ℂ) (h : m = m') :
    orderedProductChart A (B.submatrix (fun u : Fin m' → Fin l ⊕ Fin r => u ∘ Fin.cast h) id) =
      (orderedProductChart A B).submatrix
        (fun u : Fin (n + m') → Fin l ⊕ Fin r => u ∘ Fin.cast (congrArg (n + ·) h)) id := by
  subst h
  rfl

theorem append_reassoc_inner {T : Type} {n₁ n₂ n₃ n₄ n₅ : ℕ} (x : Fin n₁ → T) (y : Fin n₂ → T) (z : Fin n₃ → T)
    (w : Fin n₄ → T) (v : Fin n₅ → T) (h : n₁ + (n₂ + ((n₃ + n₄) + n₅)) = n₁ + (n₂ + (n₃ + (n₄ + n₅)))) :
    Fin.append x (Fin.append y (Fin.append (Fin.append z w) v)) =
      Fin.append x (Fin.append y (Fin.append z (Fin.append w v))) ∘ Fin.cast h := by
  rw [Fin.append_assoc z w v]
  simp only [Fin.append_cast_right]

end Recast

/-- **The chart `ambChart * Ξ` is the letterwise chart of `𝒱`**, its pins regrouped. -/
theorem vChart_eq (N : ℕ) (h : len (listWord D period N) + (len (leftWord D period (period - 1)) +
      (len (leftWord D period 1) + (len (leftWord D period (period - 1)) + len (leftWord D period 1)))) =
    len (listWord D period N) + (len (leftWord D period (period - 1)) +
      ((len (leftWord D period 1) + len (leftWord D period (period - 1))) + len (leftWord D period 1)))) :
    (vChart M N).submatrix (fun u => u ∘ Fin.cast h) id = vLetterChart M N := by
  have hK : orderedProductChart (legChart D period 1)
      (orderedProductChart (legChart D period (period - 1)) (legChart D period 1)) *
      ((Corner.hostZChart S.charts ⊗ₖ S.charts.right.maskedSource).submatrix
        (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm id) =
      (orderedProductChart (zChart (D := D) (period := period) (S := S))
        (yChart (D := D) (period := period) (S := S))).submatrix
        (fun u => u ∘ Fin.cast (Nat.add_assoc _ _ _)) id := by
    rw [← orderedProductChart_assocRight, Matrix.submatrix_mul_equiv _ _ _ _ _, orderedProductChart_mul_kronecker]
  have e1 : vChart M N = orderedProductChart (listChart M N)
      (orderedProductChart (yBarChart (D := D) (period := period) (S := S))
        ((orderedProductChart (zChart (D := D) (period := period) (S := S))
          (yChart (D := D) (period := period) (S := S))).submatrix
          (fun u => u ∘ Fin.cast (Nat.add_assoc _ _ _)) id)) := by
    rw [vChart, ambEmbed_eq_kronecker, ambChart, orderedProductChart_mul_kronecker, Matrix.mul_one,
      orderedProductChart_mul_kronecker, hK]
  rw [e1, orderedProductChart_submatrix_cast_right, orderedProductChart_submatrix_cast_right,
    Matrix.submatrix_submatrix]
  ext u v
  simp only [Matrix.submatrix_apply, Function.comp_apply, id]
  congr 1

include xfer roots conj keep in
/-- **`Q_ι` is a member at the letterwise chart of `𝒱`.** -/
theorem transferRangeProj_mem_letter (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    Corner.transferRangeProj M (N + 1) r ∈ (LP).currentCodeMapBank (vShores D period N) (vShores D period N)
      (vCurrents D period N) (vCurrents D period N) (vLetterChart M N) (vLetterChart M N) := by
  have hQ := transferRangeProj_mem M xfer roots conj keep positive N r
  have h : len (listWord D period N) + (len (leftWord D period (period - 1)) +
      ((len (leftWord D period 1) + len (leftWord D period (period - 1))) + len (leftWord D period 1))) =
    len (listWord D period N) + (len (leftWord D period (period - 1)) +
      (len (leftWord D period 1) + (len (leftWord D period (period - 1)) + len (leftWord D period 1)))) := by
    omega
  have hs : ambShores D period N ∘ Fin.cast h = vShores D period N := by
    simp only [ambShores, vShores]
    rw [append_reassoc_inner _ _ _ _ _ h]
  have hc : ambCurrents D period N ∘ Fin.cast h = vCurrents D period N := by
    simp only [ambCurrents, vCurrents]
    rw [append_reassoc_inner _ _ _ _ _ h]
  have hch : (vChart M N).submatrix (fun pins => pins ∘ Fin.cast h.symm) (Equiv.refl _) = vLetterChart M N := by
    rw [Equiv.coe_refl]
    exact vChart_eq M N h.symm
  have k := (LP).currentCodeMapBank_recastCuts hQ h h hs hs hc hc (Equiv.refl _) (Equiv.refl _) hch hch
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using k

include xfer roots conj keep in
/-- **The finite-type input of Lemma 13.3 for `Q_ι`** (Lemma 15.36): the powers of the projection transported by
the passage `c_𝒱` lie on finitely many lines. -/
theorem transfer_finitePowerRays (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) :
    FinitePowerRays (transportedProjection (Corner.transferAmbPass M (N + 1)) (Corner.transferRangeProj M (N + 1) r)) := by
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  let Ad : BankAdjointData (LP) := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  exact finitePowerRays_transportedProjection_of_passage Ad (d_iso M) (vLetter_iso M N) (vLetter_iso M N)
    (C.finite_markedRays_of_rawType finite _) (transferAmbPass_mem M xfer roots conj keep positive N)
    (leftFine_wire M xfer) (transferRangeProj_mem_letter M xfer roots conj keep positive N r)

end SymPlGH.Paper.Section15Steps
