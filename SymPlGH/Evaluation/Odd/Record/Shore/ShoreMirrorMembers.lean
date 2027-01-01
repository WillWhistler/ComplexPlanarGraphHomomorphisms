module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreRightLetters
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreHostActual
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreSeedMember
public import SymPlGH.Evaluation.Odd.Structure.FineTransposePalette
public import SymPlGH.Evaluation.Odd.Structure.ShoreMirrorSource
public import SymPlGH.Problem.CurrentCodeMapBankShoreSwap
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle

@[expose] public section

attribute [local simp] Function.swap

/-!
# The natural maps of the mirror shore as exact bank members (Section 15 and Lemma 15.16)

Section 15 (the natural maps of the palette at the charged letters are actual), Lemma 15.16 (the construction on
the other shore: the T-form of Corollary 15.10, the four-cycle `S'` and the self-passage `R_R` of `D_R` with the same
properties, and the source identification of `W` with `F(V_(R,-1))`; this is the construction for the core `H^*` with
the shores exchanged), Section 15 (the coordinate maps of the charge objects).

The natural maps of the mirror shore are members of the exact bank of the local palette at the charts of their base
letters:

* the coordinate maps of the right charged letters: the products `V_(R,-1) ⊗ A_R → V_(R,-1)`, `A_R ⊗ V_(R,-1) →
  V_(R,-1)` (`rightCopy_mem`), the unit of `A_R` (`rightUnit_mem`), the cup and the cap of `V_(R,-1)`
  (`rightCup_mem`, `rightCap_mem`), as on the left shore with the right pins;
* the coordinate product and the unit of `D_R` (`rightFineCopy_mem`, `rightFineUnit_mem`), from the copy of the right
  fine strand of the fine family;
* the self-passage `R_R` (`mirrorRR_mem`): the conjugate of the exchange of the right fine strand of the fine family,
  a member by the conjugation of the fine palette (its mirror placement), transferred to the local palette;
* the passage `S'` of the mirror S-host, the transit of the T-form (`mirrorTransit_mem`): the transit of the transposed
  fine palette (`transitS_fine_mem` at `SupportFinePalette.transpose`), read back through the exchange of the shores;
* the source `H : V_(R,-1) → V` (`mirrorSource_mem`) and the mirror seed `wR = q^(-1/2) Hᴴ w` (`mirrorSeed_mem`).
* the chart `G' : D_R ⊗ A_L → V_(R,-1) ⊗ V_(R,1)` (`mirrorChart_mem`): `G' = q^(-1/2) (m ⊗ 1)(J_R ⊗ (Hᴴ ⊗ Hᵀ) copy)`
  (`mirrorChart_eq`) with the coordinate copy of `A_L` into `V ⊗ Vᵛ` (`leftCopyOut_mem`), the adjoint source, its
  conjugate `Hᵀ : Vᵛ → V_(R,1)` (`mirrorSourceT_mem`, through the conjugation of the local palette, `local_conjugate`),
  the fine incidence `J_R` (`rightFineIncidence_mem`) and the coordinate product of `A_R` with `V_(R,-1)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed Word
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Kronecker

section Swap

variable {q : ℕ}

/-- The physical pins of the left colours read through the exchange of the shores are those of the right colours. -/
theorem leftColour_pinChart_swap :
    (physicalPinChart (leftColourEmbedding q q)).submatrix (fun x => Sum.swap ∘ x) id =
      physicalPinChart (controlEmbedding q q) := by
  ext x i
  simp only [Matrix.submatrix_apply, id, physicalPinChart, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    have := congrFun h j
    change Sum.swap (x j) = Sum.inl i at this
    change x j = Sum.inr i
    rw [← Sum.swap_swap (x j), this]
    rfl
  · intro h
    funext j
    have := congrFun h j
    change x j = Sum.inr i at this
    change Sum.swap (x j) = Sum.inl i
    rw [this]
    rfl

/-- The physical pins of the right colours read through the exchange of the shores are those of the left colours. -/
theorem control_pinChart_swap :
    (physicalPinChart (controlEmbedding q q)).submatrix (fun x => Sum.swap ∘ x) id =
      physicalPinChart (leftColourEmbedding q q) := by
  ext x i
  simp only [Matrix.submatrix_apply, id, physicalPinChart, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    have := congrFun h j
    change Sum.swap (x j) = Sum.inr i at this
    change x j = Sum.inl i
    rw [← Sum.swap_swap (x j), this]
    rfl
  · intro h
    funext j
    have := congrFun h j
    change x j = Sum.inl i at this
    change Sum.swap (x j) = Sum.inr i
    rw [this]
    rfl

/-- Swapping the shores of the rows commutes with multiplying on the right. -/
theorem submatrix_swap_mul {a : ℕ} {I J : Type} [Fintype I] (A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ)
    (B : Matrix I J ℂ) :
    (A * B).submatrix (fun x => Sum.swap ∘ x) id = A.submatrix (fun x => Sum.swap ∘ x) id * B := by
  ext x j
  simp only [Matrix.submatrix_apply, id, Matrix.mul_apply]

/-- The ordered product chart of shore-swapped charts is the shore-swapped ordered product chart. -/
theorem orderedProductChart_swap {a b : ℕ} {I J : Type} (A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ)
    (B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ) :
    (orderedProductChart A B).submatrix (fun x => Sum.swap ∘ x) id =
      orderedProductChart (A.submatrix (fun x => Sum.swap ∘ x) id) (B.submatrix (fun x => Sum.swap ∘ x) id) := by
  ext x ⟨i, j⟩
  rfl

end Swap

section Fine

variable {q : ℕ}

/-- **The transit `T` is a member of the fine palette** at the fine chart of the fine strand and the pin of the host
factor (Lemma 15.16). -/
theorem transitS_fine_mem {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) (hadamard : H.IsHadamard)
    [Nonempty S] :
    transitS CR FR hadamard ∈ X.palette.currentCodeMapBank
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
  exact transitS_mem_bank QL FR hadamard M power edge left right conj keep wire

end Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

section Charged

variable (D period)

/-- The word of a right charged letter. -/
abbrev rightWord (n : ℕ) : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  .letter (true, baseCurrent D period true n)

/-- The right base currents are additive in the grade. -/
theorem baseCurrent_right_add (a b : ℕ) :
    baseCurrent D period true a + baseCurrent D period true b = baseCurrent D period true (a + b) := by
  simp only [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge, Prod.mk_add_mk, Nat.cast_add, neg_add,
    add_zero]

/-- The right base current of grade `period - 1` is the negative of that of grade one. -/
theorem baseCurrent_right_pred_neg :
    baseCurrent D period true (period - 1) = -baseCurrent D period true 1 := by
  have hdvd := localPalette_rightOrder_dvd D period
  have hpos : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  simp only [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge, Prod.neg_mk, neg_zero, Nat.cast_one]
  congr 1
  rw [Nat.cast_sub hpos, Nat.cast_one, (ZMod.natCast_eq_zero_iff period _).mpr hdvd, zero_sub]

/-- The right base current of grade zero is neutral. -/
theorem baseCurrent_right_zero_neutral :
    (FramedCyclicPresentation.localPalette D period).CurrentNeutral true (baseCurrent D period true 0) := by
  show (baseCurrent D period true 0).2 = 0
  simp [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge]

/-- **The coordinate product of two right charged letters** is a member at their pin charts (Theorem 15.11). -/
theorem rightCopy_mem (C : FramedCyclicPresentation D period) (positive : 0 < q) (a b c : ℕ) (hc : a + b = c) :
    (coordinateCopy (C := Fin q))ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (rightWord D period a)) (shores (rightWord D period b))) (shores (rightWord D period c))
      (Fin.append (currents (rightWord D period a)) (currents (rightWord D period b)))
      (currents (rightWord D period c))
      (orderedProductChart (wordPinChart (rightWord D period a)) (wordPinChart (rightWord D period b)))
      (wordPinChart (rightWord D period c)) := by
  have h := productMat_mem_pin (thetaData C positive) true (baseCurrent D period true a)
    (baseCurrent D period true b)
  rw [baseCurrent_right_add, hc, shores_tensor, currents_tensor] at h
  have e : (coordinateCopy (C := Fin q))ᴴ = (Matrix.of fun z xy => if xy.1 = z ∧ xy.2 = z then (1 : ℂ) else 0 :
      Matrix (Fin q) (Fin q × Fin q) ℂ) := by
    refine Matrix.ext fun z xy => ?_
    obtain ⟨x, y⟩ := xy
    simp only [Matrix.conjTranspose_apply, coordinateCopy, Matrix.of_apply]
    by_cases hx : x = z
    · subst hx
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    · simp [hx]
  rw [e]
  exact h

/-- **The unit of a right charged letter of grade zero** is a member at its pin chart. -/
theorem rightUnit_mem :
    onesCol (Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (rightWord D period 0))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (rightWord D period 0)) (SymPlGH.Record.Direct.emptyChart q)
      (wordPinChart (rightWord D period 0)) :=
  unitState_mem_pin (R := FramedCyclicPresentation.localPalette D period) true
    (baseCurrent_right_zero_neutral D period)

/-- **The cup of the mirror wire** `𝟙 → V_(R,-1) ⊗ V_(R,1)` is a member at the pin charts. -/
theorem rightCup_mem (C : FramedCyclicPresentation D period) (positive : 0 < q) :
    (coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (Fin.append (shores (rightWord D period 1)) (shores (rightWord D period (period - 1))))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (Fin.append (currents (rightWord D period 1)) (currents (rightWord D period (period - 1))))
      (SymPlGH.Record.Direct.emptyChart q)
      (orderedProductChart (wordPinChart (rightWord D period 1))
        (wordPinChart (rightWord D period (period - 1)))) := by
  have h := cupMat_mem_pin (thetaData C positive) true (baseCurrent D period true 1)
  rw [← baseCurrent_right_pred_neg, shores_tensor, currents_tensor] at h
  have e : coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ =
      (Matrix.of fun yy (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0 : Matrix (Fin q × Fin q) Unit ℂ) := by
    refine Matrix.ext fun xy u => ?_
    obtain ⟨x, y⟩ := xy
    simp only [Matrix.mul_apply, coordinateCopy, CodeFamily.Carrier.onesRow, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_one, mul_one]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
      simp
    · rw [Finset.sum_eq_zero (fun z _ => by
        by_cases hz : x = z
        · subst hz; simp [Ne.symm hxy]
        · simp [hz])]
      simp [hxy]
  rw [e]
  exact h

/-- **The cap of the mirror wire** `V_(R,1) ⊗ V_(R,-1) → 𝟙` is a member at the pin charts. -/
theorem rightCap_mem (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (rightWord D period (period - 1))) (shores (rightWord D period 1)))
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (Fin.append (currents (rightWord D period (period - 1))) (currents (rightWord D period 1)))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (orderedProductChart (wordPinChart (rightWord D period (period - 1))) (wordPinChart (rightWord D period 1)))
      (SymPlGH.Record.Direct.emptyChart q) := by
  have h := local_adjoint C conj keep (cupMat_mem_pin (thetaData C positive) true
    (baseCurrent D period true (period - 1)))
  have hneg : -baseCurrent D period true (period - 1) = baseCurrent D period true 1 := by
    rw [baseCurrent_right_pred_neg, neg_neg]
  rw [hneg, shores_tensor, currents_tensor] at h
  have e : CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ =
      ((Matrix.of fun yy (_ : Unit) => if yy.1 = yy.2 then (1 : ℂ) else 0 : Matrix (Fin q × Fin q) Unit ℂ))ᴴ := by
    refine Matrix.ext fun u xy => ?_
    obtain ⟨x, y⟩ := xy
    simp only [Matrix.mul_apply, coordinateCopy, CodeFamily.Carrier.onesRow, Matrix.conjTranspose_apply,
      Matrix.of_apply, one_mul]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
      simp
    · rw [Finset.sum_eq_zero (fun z _ => by
        by_cases hz : x = z
        · subst hz; simp [Ne.symm hxy]
        · simp [hz])]
      simp [hxy]
  rw [e]
  exact h

end Charged

section Conj

/-- **The bank of the local palette is closed under conjugation**, with the currents negated and the charts
conjugated (through the complex mirror of the local palette). -/
theorem local_conjugate (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {a b : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {p' : Fin b → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) Y ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Z ℂ} {T : Matrix Z Y ℂ}
    (h : T ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v p p' J K) :
    T.map (starRingEnd ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v (-p) (-p')
      (J.map (starRingEnd ℂ)) (K.map (starRingEnd ℂ)) := by
  obtain ⟨Mi⟩ := exists_localComplexMirror C
  exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_conjugate Mi.placement conj keep
    Mi.edge Mi.left Mi.right h

/-- The pin chart of a letter is real. -/
theorem wordPinChart_letter_real (c : Letter (FramedCyclicPresentation.localPalette D period)) :
    (wordPinChart (.letter c : Word (Letter (FramedCyclicPresentation.localPalette D period)))).map
      (starRingEnd ℂ) = wordPinChart (.letter c) := by
  ext z y
  simp [wordPinChart, physicalPinChart, apply_ite (starRingEnd ℂ)]

end Conj

section FineRight

variable [Nonempty pair.leftSupport]

include xfer conj keep in
/-- **The coordinate product of `D_R`** is a member at the fine chart (Theorem 15.11 and Lemma 15.16): the
adjoint of the copy of the right fine strand of the fine family, transferred to the local palette. -/
theorem rightFineCopy_mem :
    (coordinateCopy (C := pair.leftSupport))ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (rightHostAR M).word)) (shores (rightHostAR M).word)
      (Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word)) (currents (rightHostAR M).word)
      (orderedProductChart (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left))
      (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left) := by
  have h := M.family.copy true
  rw [M.family_chartR, M.family_shore, append_zero_currents'] at h
  have h' := local_adjoint C conj keep (fineToLocal_zero xfer h)
  have hc2 : Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [rightHostAR_currents M]
    exact append_zero_currents' 1 1
  rw [hc2, rightHostAR_currents M]
  exact h'

include roots in
/-- **The unit of `D_R`** is a member at the fine chart: the unit of `A_R` read through the fine incidence, with the
scale `h_L^(-1/2)` of the classes. -/
theorem rightFineUnit_mem :
    onesCol pair.leftSupport ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (rightHostAR M).word)
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (rightHostAR M).word) (SymPlGH.Record.Direct.emptyChart q)
      (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left) := by
  obtain ⟨t, ht, rt⟩ := exists_root_sqrt roots
    (n := Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact Nat.div_le_self _ _)
    (Fintype.card_pos_iff.mpr ⟨S.charts.left.referenceClass⟩)
  have hs := currentCodeMapBank_read_smul (inv_ne_zero ht) (rightUnit_mem D period)
  have e : fineIncidence S.charts.left * onesCol pair.leftSupport * (1 : Matrix Unit Unit ℂ)ᴴ =
      D.presentation.field.complexEmbedding t⁻¹ • onesCol (Fin q) := by
    rw [Matrix.conjTranspose_one, Matrix.mul_one, map_inv₀, rt]
    ext x u
    simp only [Matrix.mul_apply, fineIncidence_apply, onesCol, Matrix.of_apply, mul_one, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, hadamardClassScale]
    push_cast
    ring
  have h2 := ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rechart
    (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (rightHostAR M).word) 1 (fineIncidence S.charts.left)
    (onesCol pair.leftSupport)).mpr (by rw [e]; exact hs)
  rwa [Matrix.mul_one] at h2

include xfer in
/-- **The fine incidence `J_R : D_R → A_R`** is a member from the fine chart to the pin chart of `A_R`. -/
theorem rightFineIncidence_mem :
    fineIncidence S.charts.left ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightHostAR M).word) (shores (rightHostAR M).word) (currents (rightHostAR M).word)
      (currents (rightHostAR M).word) (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
      (wordPinChart (rightHostAR M).word) := by
  have h := ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rechart
    (wordPinChart (rightHostAR M).word) (wordPinChart (rightHostAR M).word) (fineIncidence S.charts.left) 1
    (fineIncidence S.charts.left)).mpr (by rw [Matrix.one_mul]; exact (rightFine M xfer).proj_mem)
  rwa [Matrix.mul_one] at h

end FineRight

section Host

variable [Nonempty pair.leftSupport]

include xfer in
/-- **The self-passage `R_R` of `D_R` is a member** at the fine charts (Lemma 15.16): the conjugate of
the exchange of the right fine strand of the fine family (the construction for the core `H^*`), conjugated in the
fine palette through its mirror placement and transferred to the local palette. -/
theorem mirrorRR_mem :
    (M.family.exchange true true).exchange.map (starRingEnd ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (rightHostAR M).word))
      (Fin.append (shores (rightHostAR M).word) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word))
      (orderedProductChart (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left))
      (orderedProductChart (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)) := by
  have hm : (M.family.exchange true true).exchange ∈ M.X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => M.family.shore true) (fun _ : Fin 1 => M.family.shore true))
      (Fin.append (fun _ : Fin 1 => M.family.shore true) (fun _ : Fin 1 => M.family.shore true)) 0 0
      (orderedProductChart (M.family.chart true) (M.family.chart true))
      (orderedProductChart (M.family.chart true) (M.family.chart true)) :=
    ⟨(M.family.exchange true true).placement, (M.family.exchange true true).scale,
      (M.family.exchange true true).scaleLive, (M.family.exchange true true).read⟩
  generalize (M.family.exchange true true).exchange = E at hm ⊢
  have hc := M.X.palette.currentCodeMapBank_conjugate M.X.mirror M.X.conj M.X.keep M.X.edge M.X.left M.X.right hm
  have hreal : (M.family.chart true).map (starRingEnd ℂ) = M.family.chart true := by
    rw [M.family_chartR]
    exact SymmetricCycleRead.finePhysicalChart_real S.charts.left (controlEmbedding q q)
  rw [orderedProductChart_map_star, hreal, neg_zero] at hc
  rw [M.family_chartR, M.family_shore] at hc
  have hl := fineToLocal_zero xfer hc
  have hc2 : Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [rightHostAR_currents M]
    exact append_zero_currents' 1 1
  rw [hc2]
  exact hl

include xfer in
/-- **The passage `S'` of the mirror S-host is a member** (Lemma 15.16): the transit of the T-form,
the transit of the transposed fine palette read back through the exchange of the shores, transferred to the local
palette. -/
theorem mirrorTransit_mem :
    transitS S.charts.left S.charts.leftForm M.hadamard.transpose ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (leftHostAL M).word))
      (Fin.append (shores (leftHostAL M).word) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (rightHostAR M).word))
      (orderedProductChart (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (leftHostAL M).word))
      (orderedProductChart (wordPinChart (leftHostAL M).word)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)) := by
  have h := transitS_fine_mem M.X.transpose S.charts.left S.charts.leftForm M.hadamard.transpose
  have h'' := ResiduePalette.currentCodeMapBank_of_transpose (R := M.X.palette) h
  have h' : transitS S.charts.left S.charts.leftForm M.hadamard.transpose ∈ M.X.palette.currentCodeMapBank
      (Bool.not ∘ Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true))
      (Bool.not ∘ Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)) 0 0
      ((orderedProductChart (physicalPinChart (leftColourEmbedding q q) * fineIncidence S.charts.left)
        (physicalPinChart (controlEmbedding q q))).submatrix (fun x => Sum.swap ∘ x) id)
      ((orderedProductChart (physicalPinChart (controlEmbedding q q))
        (physicalPinChart (leftColourEmbedding q q) * fineIncidence S.charts.left)).submatrix
          (fun x => Sum.swap ∘ x) id) := h''
  rw [orderedProductChart_swap, orderedProductChart_swap, submatrix_swap_mul, leftColour_pinChart_swap,
    control_pinChart_swap] at h'
  have hs1 : (Bool.not ∘ Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)) =
      Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false) := by
    funext j
    fin_cases j <;> rfl
  have hs2 : (Bool.not ∘ Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)) =
      Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) := by
    funext j
    fin_cases j <;> rfl
  rw [hs1, hs2] at h'
  have hl := fineToLocal_zero xfer h'
  have hc1 : Fin.append (currents (rightHostAR M).word) (currents (leftHostAL M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [rightHostAR_currents M, leftHostAL_currents M]
    exact append_zero_currents' 1 1
  have hc2 : Fin.append (currents (leftHostAL M).word) (currents (rightHostAR M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [rightHostAR_currents M, leftHostAL_currents M]
    exact append_zero_currents' 1 1
  rw [hc1, hc2]
  exact hl

end Host

section Source

variable (D period)

/-- **The source `H : V_(R,-1) → V`** is a member at the pin charts (Lemma 15.16, the source identification). -/
theorem mirrorSource_mem :
    core D.presentation ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (rightWord D period 1)) (shores (leftWord D period 1)) (currents (rightWord D period 1))
      (currents (leftWord D period 1)) (wordPinChart (rightWord D period 1)) (wordPinChart (leftWord D period 1)) :=
  sourceTurn_mem_pin (R := FramedCyclicPresentation.localPalette D period) (u := baseCurrent D period true 1)
    (o := baseCurrent D period false 1)
    (by simp [baseCurrent, PlacedMaskedHadamardForm.rightCyclicCharge])
    (by simp [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge])

variable {D period}

include positive roots conj keep in
/-- **The mirror seed `wR = q^(-1/2) Hᴴ w` is a member** at the pin chart of `V_(R,-1)` (Lemma 15.16), when the seed
`w` is a member at the pin chart of `V`. -/
theorem mirrorSeed_mem
    (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1))) :
    M.wR ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (rightWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (rightWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (rightWord D period 1)) := by
  have hH := local_adjoint C conj keep (mirrorSource_mem D period)
  have hs := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert wordPinChart_iso (leftWord D period 1)) hw hH
  obtain ⟨t, ht, rt⟩ := exists_root_sqrt roots (n := q) le_rfl positive
  have h3 := currentCodeMapBank_read_smul (inv_ne_zero ht) hs
  have e : M.wR = D.presentation.field.complexEmbedding t⁻¹ • ((core D.presentation)ᴴ * M.w) := by
    rw [map_inv₀, rt]
    show hadamardClassScale (Fin q) • ((core D.presentation)ᴴ * M.w) = _
    unfold hadamardClassScale
    rw [Fintype.card_fin, Complex.ofReal_inv]
  rw [e]
  exact h3

end Source

section Doubled

variable (D period) in
/-- The left base current of grade `period` is that of grade zero. -/
theorem baseCurrent_left_period : baseCurrent D period false period = baseCurrent D period false 0 := by
  have hdvd := localPalette_leftOrder_dvd D period
  simp only [baseCurrent, PlacedMaskedHadamardForm.leftCyclicCharge, Nat.cast_zero]
  rw [(ZMod.natCast_eq_zero_iff period _).mpr hdvd]

variable (D period) in
/-- **The coordinate copy of `A_L` into `V ⊗ Vᵛ`** is a member at the pin charts (Theorem 15.11). -/
theorem leftCopyOut_mem (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    coordinateCopy (C := Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (leftWord D period 0)) (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (currents (leftWord D period 0))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (wordPinChart (leftWord D period 0))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1)))) := by
  have hpos : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  have h0 := local_adjoint C conj keep (leftCopy_mem D period C positive 1 (period - 1) period
    (Nat.add_sub_cancel' hpos))
  rw [Matrix.conjTranspose_conjTranspose] at h0
  have h1 : coordinateCopy (C := Fin q) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (leftWord D period 0))
      (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1))))
      (currents (leftWord D period period))
      (Fin.append (currents (leftWord D period 1)) (currents (leftWord D period (period - 1))))
      (wordPinChart (leftWord D period 0))
      (orderedProductChart (wordPinChart (leftWord D period 1)) (wordPinChart (leftWord D period (period - 1)))) :=
    h0
  refine currentCodeMapBank_retarget _ h1 (fun j => ?_) (fun j => ?_)
  · change ((baseCurrent D period false 0) - (baseCurrent D period false period)).1 = 0
    rw [baseCurrent_left_period, sub_self]
    rfl
  · rw [sub_self]
    generalize (Fin.append (shores (leftWord D period 1)) (shores (leftWord D period (period - 1)))) j = b
    cases b <;> rfl

variable (D period) in
/-- **The transposed source `Hᵀ : Vᵛ → V_(R,1)`** is a member at the pin charts: the conjugate of the adjoint source. -/
theorem mirrorSourceT_mem (C : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    (core D.presentation)ᵀ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (leftWord D period (period - 1))) (shores (rightWord D period (period - 1)))
      (currents (leftWord D period (period - 1))) (currents (rightWord D period (period - 1)))
      (wordPinChart (leftWord D period (period - 1))) (wordPinChart (rightWord D period (period - 1))) := by
  have h := local_conjugate C conj keep (local_adjoint C conj keep (mirrorSource_mem D period))
  rw [wordPinChart_letter_real, wordPinChart_letter_real] at h
  have e : ((core D.presentation)ᴴ).map (starRingEnd ℂ) = (core D.presentation)ᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [e] at h
  have h1 : (core D.presentation)ᵀ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (leftWord D period (period - 1))) (shores (rightWord D period (period - 1)))
      (-(currents (leftWord D period 1))) (-(currents (rightWord D period 1)))
      (wordPinChart (leftWord D period (period - 1))) (wordPinChart (rightWord D period (period - 1))) := h
  refine currentCodeMapBank_retarget _ h1 (fun j => ?_) (fun j => ?_)
  · change ((baseCurrent D period false (period - 1)) - -(baseCurrent D period false 1)).1 = 0
    rw [baseCurrent_left_pred_neg, sub_self]
    rfl
  · change (-(baseCurrent D period true 1) - (baseCurrent D period true (period - 1))).2 = 0
    rw [baseCurrent_right_pred_neg, sub_self]
    rfl

variable (D period) in
/-- **The doubled source `(Hᴴ ⊗ Hᵀ) copy : A_L → V_(R,-1) ⊗ V_(R,1)`** is a member at the pin charts. -/
theorem mirrorDoubleSource_mem (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    ((core D.presentation)ᴴ ⊗ₖ (core D.presentation)ᵀ) * coordinateCopy (C := Fin q) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (leftWord D period 0))
      (Fin.append (shores (rightWord D period 1)) (shores (rightWord D period (period - 1))))
      (currents (leftWord D period 0))
      (Fin.append (currents (rightWord D period 1)) (currents (rightWord D period (period - 1))))
      (wordPinChart (leftWord D period 0))
      (orderedProductChart (wordPinChart (rightWord D period 1)) (wordPinChart (rightWord D period (period - 1)))) := by
  have hc := leftCopyOut_mem D period C positive conj keep
  have hH := local_adjoint C conj keep (mirrorSource_mem D period)
  have hT := mirrorSourceT_mem D period C conj keep
  have hp := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel hH hT
  have iso := orderedProductChart_isometry (wordPinChart (leftWord D period 1))
    (wordPinChart (leftWord D period (period - 1))) (wordPinChart_iso _) (wordPinChart_iso _)
  exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series (by convert iso) hc hp

/-- The entries of the double source are products of entries of the core and its conjugate. -/
theorem doubleSource_apply (i j y : Fin q) :
    (((core D.presentation)ᴴ ⊗ₖ (core D.presentation)ᵀ) * coordinateCopy (C := Fin q)) (i, j) y =
      (core D.presentation)ᴴ i y * (core D.presentation)ᵀ j y := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (y, y)]
  · simp [coordinateCopy, Matrix.kroneckerMap_apply]
  · intro ab hab
    simp [coordinateCopy, hab]

/-- The mirror chart at the Hadamard class scale is the scaled reindexed double source. -/
theorem mirrorChart_eq (t : ℂ) (ht : t = hadamardClassScale (Fin q)) {T : Type} [Fintype T] (J : Matrix (Fin q) T ℂ) :
    outerChartL (core D.presentation)ᴴ J =
      t • (((coordinateCopy (C := Fin q))ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        ((J ⊗ₖ (((core D.presentation)ᴴ ⊗ₖ (core D.presentation)ᵀ) * coordinateCopy (C := Fin q))).submatrix
          (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)) id)) := by
  subst ht
  ext ⟨i, j⟩ ⟨l, y⟩
  rw [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_eq_single ((i, i), j)]
  · simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply_eq, doubleSource_apply, outerChartL, Matrix.of_apply,
      smul_eq_mul, coordinateCopy, ite_true, star_one, mul_one, Matrix.transpose_apply, star_star]
    ring
  · rintro ⟨⟨k, i'⟩, j'⟩ hne
    simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, coordinateCopy, Matrix.one_apply]
    by_cases h1 : (k, i') = (i, i)
    · have h2 : j ≠ j' := by
        intro h
        apply hne
        rw [Prod.mk.injEq] at h1
        rw [h1.1, h1.2, h]
      simp [h1, h2]
    · simp [h1]

end Doubled

section Chart

variable [Nonempty pair.leftSupport]

include xfer positive conj keep roots in
/-- **The chart `G' : D_R ⊗ A_L → V_(R,-1) ⊗
V_(R,1)` of the mirror shore is a member** (Lemma 15.16, with `G_L` and `G_R` actual): `G' =
q^(-1/2) (m ⊗ 1)(J_R ⊗ (Hᴴ ⊗ Hᵀ) copy)` with the coordinate product `m` of `A_R` with
`V_(R,-1)`, the fine incidence `J_R`, the adjoint source `Hᴴ`, its conjugate `Hᵀ` and the coordinate copy of `A_L`
into `V ⊗ Vᵛ`. -/
theorem mirrorChart_mem :
    outerChartL (core D.presentation)ᴴ (fineIncidence S.charts.left) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (leftHostAL M).word))
      (Fin.append (shores (rightWord D period 1)) (shores (rightWord D period (period - 1))))
      (Fin.append (currents (rightHostAR M).word) (currents (leftHostAL M).word))
      (Fin.append (currents (rightWord D period 1)) (currents (rightWord D period (period - 1))))
      (orderedProductChart (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (leftHostAL M).word))
      (orderedProductChart (wordPinChart (rightWord D period 1)) (wordPinChart (rightWord D period (period - 1)))) := by
  have hJ := rightFineIncidence_mem M xfer
  have hB := mirrorDoubleSource_mem D period C positive conj keep
  have hJB := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel hJ hB
  have hA := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_assocOutputLeft hJB
  have hprod := rightCopy_mem D period C positive 0 1 1 rfl
  have hW := one_mem_bank_pinChart (thetaData C positive) (rightWord D period (period - 1)) (Equiv.refl _)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id] at hW
  have hq := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel hprod hW
  have iso := orderedProductChart_isometry
    (orderedProductChart (wordPinChart (rightWord D period 0)) (wordPinChart (rightWord D period 1)))
    (wordPinChart (rightWord D period (period - 1)))
    (orderedProductChart_isometry _ _ (wordPinChart_iso _) (wordPinChart_iso _)) (wordPinChart_iso _)
  have hs := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert iso; all_goals rfl) hA hq
  obtain ⟨t, ht, rt⟩ := exists_root_sqrt roots (n := q) le_rfl positive
  have h3 := currentCodeMapBank_read_smul (inv_ne_zero ht) hs
  rw [mirrorChart_eq (D.presentation.field.complexEmbedding t⁻¹) (by
    rw [map_inv₀, rt]
    unfold hadamardClassScale
    rw [Fintype.card_fin, Complex.ofReal_inv])]
  exact h3

end Chart

end SymPlGH.Evaluation.Odd.Record
