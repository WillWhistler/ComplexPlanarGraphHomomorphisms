module

public import SymPlGH.Even.Direct.CarrierWReader
public import SymPlGH.Even.Direct.CarryClassRight

/-!
# The reader square of a carrier at the gate of `A_R`

Lemma 14.24: on `W : a → b` the copy `D_(v_a)` is used on the input side of its action and `D_(v_b)`
on the carried side, and at a `B` gate the reader square is the restriction to `θ(D)` of the cable identity for
evaluation; `c_(v,B) = g⁻¹` for every copy; the cable of `h^(a)` through
`End(W)` restricts to `θ(D_R)` as `g`; the cable identity for evaluation is `h (I ⊗ ev) = (ev ⊗ I)(I ⊗ h)(c ⊗ I)` for a
passage `h` with cable `c`, and restricted on `End(W)` to `θ(D_R)` it reads
`h^(a) (I ⊗ m_D) = (m_D ⊗ I)(I ⊗ h^(a))(g ⊗ I)`; the matched blocks are `R_(yy) = E_J` for `y` in the class `J`.

The physical passage `h` of `A_R` through the carrier `W` of a tag exchanges the matched vectors: `e_y ⊗ v_(J(y))` goes
to `v_(J(y)) ⊗ e_y` (`packetAt_rightPoint`). So the restriction of its cable to the diagonal reader `θ(e_J) = E_J`
sends `e_y ⊗ e_(J(y))` to `e_(J(y)) ⊗ e_y` (`readerRestriction_pair`); so does `g` (Lemma 14.24). One matched row
per class is an anchor of every colour of `D_R`, and the anchors identify the restriction with `g`
(Lemma 13.12): the cable of `h` carries `θ` through `g = (c_(v,B))ᴴ` (`carrierRight_cable`). With the evaluation
identity of the proof of Lemma 14.24, restricted to `θ(D)`, this is the reader square of the carrier at the gate of
`A_R` (`carrierRight_readerSquare`). The mate carrier `Wᵛ` has the opposite passage, with the same matched vectors,
and the same square (`carrierRight_cable_dual`, `carrierRight_readerSquare_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

/-! ## A matched pair of a passage and the diagonal reader -/

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition Matrix SymPlGH.Evaluation.Frames
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {X U : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]

/-- The column `J` of the blocks of a passage at a matched pair `(y, J)`. -/
theorem pair_column {f : Matrix (X × U) (U × X) ℂ} {y : U} {J : X}
    (h : f *ᵥ (Pi.single (y, J) 1 : U × X → ℂ) = Pi.single (J, y) 1) (m : U) (x : X) :
    passageBlock f m y x J = if x = J ∧ m = y then 1 else 0 := by
  have e := congrFun h (x, m)
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero,
    Fintype.sum_prod_type] at e
  simp only [passageBlock]
  rw [← e]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The row `J` of the blocks of a passage with block projections at a matched pair `(y, J)`. -/
theorem pair_row {f : Matrix (X × U) (U × X) ℂ} (blocks : CheckerboardBlockProjections f) {y : U} {J : X}
    (h : f *ᵥ (Pi.single (y, J) 1 : U × X → ℂ) = Pi.single (J, y) 1) (k : U) (x : X) :
    passageBlock f y k J x = if k = y ∧ x = J then 1 else 0 := by
  have rowEntry : passageBlock f y k x J = if k = y ∧ x = J then 1 else 0 := by
    by_cases hk : k = y
    · subst hk
      rw [pair_column h]
      by_cases hx : x = J <;> simp [hx]
    · have orth := congrArg (fun M : Matrix X X ℂ => M x J) (blocks.rowProduct y k y)
      simp only [ite_eq_right hk, Matrix.zero_apply, Matrix.mul_apply, pair_column h] at orth
      simp only [hk, false_and, ite_false]
      rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)] at orth
      simpa using orth
  have herm := congrArg (fun M : Matrix X X ℂ => M J x) (blocks.hermitian y k).eq
  simp only [Matrix.conjTranspose_apply] at herm
  rw [← herm, rowEntry]
  split_ifs <;> simp

/-- **A matched pair passes the restriction of the cable to the diagonal reader** (Section 13): if the passage
sends `e_y ⊗ e_J` to `e_J ⊗ e_y`, so does the restriction of its cable to `θ(e_J) = E_J`. -/
theorem readerRestriction_pair {f : Matrix (X × U) (U × X) ℂ} (blocks : CheckerboardBlockProjections f) {y : U}
    {J : X} (h : f *ᵥ (Pi.single (y, J) 1 : U × X → ℂ) = Pi.single (J, y) 1) :
    readerRestriction f (diagonalReaderOf (Equiv.refl X)) *ᵥ (Pi.single (y, J) 1 : U × X → ℂ) =
      Pi.single (J, y) 1 := by
  have column := pair_column h
  have rowEntry' := pair_row blocks h
  have diag : diagonalReaderOf (Equiv.refl X) *ᵥ (Pi.single J 1 : X → ℂ) = Pi.single (J, J) 1 := by
    funext ⟨x, z⟩
    simp only [Matrix.mulVec, dotProduct, diagonalReaderOf, Matrix.of_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq, Equiv.refl_apply]
  have cable : mixedProbePassage f f *ᵥ tensorVec (Pi.single y 1) (diagonalReaderOf (Equiv.refl X) *ᵥ
      Pi.single J 1) = tensorVec (diagonalReaderOf (Equiv.refl X) *ᵥ Pi.single J 1) (Pi.single y 1) := by
    rw [diag]
    funext ⟨⟨x, z⟩, k⟩
    simp only [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type, mixedProbePassage_apply,
      Pi.single_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, and_self]
    rw [Finset.sum_eq_single y]
    · rw [column, rowEntry']
      by_cases hx : x = J <;> by_cases hz : z = J <;> by_cases hk : k = y <;> simp [hx, hz, hk]
    · intro m _ hm
      rw [column]
      simp [hm]
    · simp
  have single : (Pi.single (y, J) 1 : U × X → ℂ) = tensorVec (Pi.single y 1) (Pi.single J 1) := by
    funext ⟨p, r⟩
    by_cases hp : p = y <;> by_cases hr : r = J <;> simp [tensorVec, hp, hr]
  have single' : (Pi.single (J, y) 1 : X × U → ℂ) = tensorVec (Pi.single J 1) (Pi.single y 1) := by
    funext ⟨p, r⟩
    by_cases hp : p = J <;> by_cases hr : r = y <;> simp [tensorVec, hp, hr]
  rw [single, single', readerRestriction, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_tensorVec,
    Matrix.one_mulVec, cable, kron_mulVec_tensorVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    diagonalReaderOf_isometry, Matrix.one_mulVec]

/-- **The opposite passage keeps a matched pair** (the mate of a passage with block projections). -/
theorem oppositeProbePassage_pair {f : Matrix (X × U) (U × X) ℂ} (blocks : CheckerboardBlockProjections f) {y : U}
    {J : X} (h : f *ᵥ (Pi.single (y, J) 1 : U × X → ℂ) = Pi.single (J, y) 1) :
    oppositeProbePassage f *ᵥ (Pi.single (y, J) 1 : U × X → ℂ) = Pi.single (J, y) 1 := by
  funext ⟨x, m⟩
  have row := pair_row blocks h m x
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
  simp only [and_self, ite_true]
  change passageBlock f y m J x = _
  rw [row]
  by_cases hx : x = J <;> by_cases hm : m = y <;> simp [hx, hm]

end SymPlGH.TwoSorted.FramedProductData

/-! ## The carrier of a tag at the gate of `A_R` -/

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- The passage `c^t` of the class code through `A_R` (`g⁻¹` at every source), read on the fine classes. -/
abbrev classStrandR (t : NativeSourceUnit period phasePeriod) :
    Matrix (Fin q × carrierFine D DR) (carrierFine D DR × Fin q) ℂ :=
  codeStrandR D DL DR C t .classCode

/-- The passage `g⁻¹` of the class code through `A_R` is the adjoint of `g` (Lemma 14.24), at every source. -/
theorem exists_codeStrandR_classCode_adjoint :
    ∃ G : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding (fun _ : Fin 1 => true)
        (entranceCodeWord .classCode) (physicalPinChart (singleHostNumbering (rightCarryColour q q)))
        (entranceCodeChart D DL DR C .classCode),
      (∀ t, (classStrandR D DL DR C t)ᴴ = G.exchange) ∧
      ∀ y, G.exchange *ᵥ Pi.single (y, (FramedProductData.rightCarryChartForControl (half := 1) D DR.control
          C.positive C.hadamard C.fine C.fine).fine y) 1 =
        Pi.single ((FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard
          C.fine C.fine).fine y, y) 1 := by
  obtain ⟨Gg, hGg, matchG⟩ := D.exists_originalBankRightFineOwnPassage DL DR C
  refine ⟨Gg, fun t => ?_, matchG⟩
  rw [hGg]
  change ((reverseEndCoarsePassage _)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_conjTranspose]

/-- The fine classes of the strand colours exhaust the classes. -/
theorem rightCarryChart_fine_surjective :
    Function.Surjective (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard
      C.fine C.fine).fine := by
  intro c
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (((FramedProductData.rightCarryChartForControl (half := 1) D DR.control
    C.positive C.hadamard C.fine C.fine).fineCount c).symm ▸
      (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
        C.fine).finePositive)
  exact ⟨y, (Finset.mem_filter.mp hy).2⟩

/-- The point of the passage of `A_R` through the carrier of a tag, at the fine classes of the base chart (the fine
classes do not depend on the power of the tag). -/
theorem packetAt_rightPoint_base (tag : RightCarryLabel period phasePeriod) (y : Fin q) :
    (C.packetAt DL.control tag).val.right.operator *ᵥ Pi.single (y, (FramedProductData.rightCarryChartForControl
        (half := 1) D DR.control C.positive C.hadamard C.fine C.fine).fine y) 1 =
      Pi.single ((FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
        C.fine).fine y, y) 1 :=
  C.packetAt_rightPoint DL.control tag y

include finite in
/-- **The cable of the passage of `A_R` through a carrier restricts to the diagonal reader as `g`**
(Lemmas 13.12 and 14.24): `c (I ⊗ θ) = (θ ⊗ I) (c_(v,B))ᴴ`, the anchors being one matched row `(y, J(y))` per class. -/
theorem carrierRight_cable (tag : RightCarryLabel period phasePeriod) (t₀ : NativeSourceUnit period phasePeriod) :
    mixedProbePassage (C.packetAt DL.control tag).val.right.operator (C.packetAt DL.control tag).val.right.operator *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ diagonalReaderOf (Equiv.refl (carrierFine D DR))) =
      (diagonalReaderOf (Equiv.refl (carrierFine D DR)) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        (classStrandR D DL DR C t₀)ᴴ := by
  obtain ⟨G, hG, matchG⟩ := exists_codeStrandR_classCode_adjoint D DL DR C
  have onto := rightCarryChart_fine_surjective D DR C
  let S := G.rechart (J' := DR.control.hostPacketCut.chart) rfl (classReaderCut_chart_eq D DL DR C tag).symm
  refine D.cable_restricts_of_anchor DL.control ((C.packetAt DL.control tag).val.right.paid DR.control)
    (C.packetAt DL.control tag).val.right.blocks (carrierClassReaderIn D DL DR C tag)
    (carrierClassReaderOut D DL DR C tag) (diagonalReaderOf_isometry _) (diagonalReaderOf_unit _) finite S
    (crossingProbe DR.control (C.source DL.control t₀)) (Function.surjInv onto) (fun J => ?_)
    ((NativeProbeExchange.rechart_exchange _ _ _).trans (hG t₀).symm)
  have hJ := Function.surjInv_eq onto J
  have point := packetAt_rightPoint_base D DL DR C tag (Function.surjInv onto J)
  have hmatch := matchG (Function.surjInv onto J)
  rw [hJ] at point hmatch
  rw [FramedProductData.readerRestriction_pair (C.packetAt DL.control tag).val.right.blocks point,
    NativeProbeExchange.rechart_exchange, hmatch]

include finite in
/-- **The cable of the mate passage of `A_R` through the mate carrier restricts to the diagonal reader as `g`**
(Section 13): the opposite passage keeps the matched rows. -/
theorem carrierRight_cable_dual (tag : RightCarryLabel period phasePeriod) (t₀ : NativeSourceUnit period phasePeriod) :
    mixedProbePassage (oppositeProbePassage (C.packetAt DL.control tag).val.right.operator)
        (oppositeProbePassage (C.packetAt DL.control tag).val.right.operator) *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ diagonalReaderOf (Equiv.refl (carrierFine D DR))) =
      (diagonalReaderOf (Equiv.refl (carrierFine D DR)) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        (classStrandR D DL DR C t₀)ᴴ := by
  obtain ⟨G, hG, matchG⟩ := exists_codeStrandR_classCode_adjoint D DL DR C
  have onto := rightCarryChart_fine_surjective D DR C
  let S := G.rechart (J' := DR.control.hostPacketCut.chart) rfl (classReaderCut_chart_eq D DL DR C tag).symm
  have blocks := (C.packetAt DL.control tag).val.right.blocks
  refine D.cable_restricts_of_anchor DL.control
    (((C.packetAt DL.control tag).val.right.paid DR.control).genuineProbeMate DR.control blocks.hermitian)
    (CheckerboardBlockProjections.opposite blocks) (carrierDualClassReaderIn D DL DR C tag)
    (carrierDualClassReaderOut D DL DR C tag) (diagonalReaderOf_isometry _) (diagonalReaderOf_unit _) finite S
    (crossingProbe DR.control (C.source DL.control t₀)) (Function.surjInv onto) (fun J => ?_)
    ((NativeProbeExchange.rechart_exchange _ _ _).trans (hG t₀).symm)
  have hJ := Function.surjInv_eq onto J
  have point := packetAt_rightPoint_base D DL DR C tag (Function.surjInv onto J)
  have hmatch := matchG (Function.surjInv onto J)
  rw [hJ] at point hmatch
  rw [FramedProductData.readerRestriction_pair (CheckerboardBlockProjections.opposite blocks)
    (FramedProductData.oppositeProbePassage_pair blocks point), NativeProbeExchange.rechart_exchange, hmatch]

include finite in
/-- **The reader square of a carrier at the gate of `A_R`** (Lemma 14.24): with `h` the passage of
`A_R` through the carrier and `θ(e_J) = E_J`, `h_(k a) E_j = Σ_(j', b) (c_(v,B))ᴴ((j', b), (a, j)) E_(j') h_(k b)`. -/
theorem carrierRight_readerSquare (tag : RightCarryLabel period phasePeriod) (t₀ : NativeSourceUnit period phasePeriod)
    (k a : Fin q) (j : carrierFine D DR) :
    passageBlock (C.packetAt DL.control tag).val.right.operator k a *
        embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) j =
      ∑ j', ∑ b, (classStrandR D DL DR C t₀)ᴴ (j', b) (a, j) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) j' *
          passageBlock (C.packetAt DL.control tag).val.right.operator k b) :=
  passage_action_square (C.packetAt DL.control tag).val.right.blocks _ _
    (carrierRight_cable D DL DR C finite tag t₀) k a j

include finite in
/-- **The reader square of the mate carrier at the gate of `A_R`**, with the same passage `g⁻¹` of the class code
(Lemma 14.24: `c_(v,B) = g⁻¹` for every copy, in particular for the variant `v_b` reading the mate). -/
theorem carrierRight_readerSquare_dual (tag : RightCarryLabel period phasePeriod)
    (t₀ : NativeSourceUnit period phasePeriod) (k a : Fin q) (j : carrierFine D DR) :
    passageBlock (oppositeProbePassage (C.packetAt DL.control tag).val.right.operator) k a *
        embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) j =
      ∑ j', ∑ b, (classStrandR D DL DR C t₀)ᴴ (j', b) (a, j) •
        (embeddedOperator (diagonalReaderOf (Equiv.refl (carrierFine D DR))) j' *
          passageBlock (oppositeProbePassage (C.packetAt DL.control tag).val.right.operator) k b) :=
  passage_action_square (CheckerboardBlockProjections.opposite (C.packetAt DL.control tag).val.right.blocks) _ _
    (carrierRight_cable_dual D DL DR C finite tag t₀) k a j

end SymPlGH.Record.Direct
