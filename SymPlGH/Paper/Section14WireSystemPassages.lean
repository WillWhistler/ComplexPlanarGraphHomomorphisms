module

public import SymPlGH.Paper.Section14WireSystemTrees
public import SymPlGH.Paper.Section14WireSystemBaseVectorsSystem
public import SymPlGH.Paper.Section14StepsSystemDatum
public import SymPlGH.Paper.Section14StepsOwnPassageRealisable
public import SymPlGH.Paper.Section14StepsWeightWireKap
public import SymPlGH.Paper.Section14StepsClassChannelAt
public import SymPlGH.Paper.Section14StepsOtherPassageCompressed
public import SymPlGH.Paper.Section14StepsSquareClassRight

/-!
# The colours pass every string of the system by realisable passages (Section 14.6, Lemma 14.19)

For the wire system of Lemma 14.19, framed at the datum (`framing F`), the colour of each side passes every string
`𝕐` by a realisable passage whose blocks are the passages of the wire type of `𝕐`: the left colour wire with the
blocks `P_{zx}[𝕐]`, the right colour wire with the blocks `P'_{ŷy}[𝕐]`.

* `realisablePassageC_join`: the colour passing two wires side by side passes the first and then the second.
* `realisablePassageC_dual`: a colour wire equal to its dual passes the dual wire by the mate of the passage.
* `realisablePassageC_empty`: the empty string is passed by the identity.
* `realisablePassageC_compress`: a passage through the matrices of a colour wire, compressed to a displacement wire.
* `passM_realisableC`, `compressionPass_realisableC`, `compressionPass_realisableC_right`: the passages of the own and
  of the other colour through a displacement wire, at the currents of the frame.
* `system_passL`, `system_passR`: every string of the system.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem
open scoped Kronecker

section Generic

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}
variable {A X₁ X₂ : Type} [Fintype A] [DecidableEq A] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

/-- **The passage through two wires side by side**: the colour passes the first wire and then the second. -/
def joinPass (f₁ : Matrix (X₁ × A) (A × X₁) ℂ) (f₂ : Matrix (X₂ × A) (A × X₂) ℂ) :
    Matrix ((X₁ × X₂) × A) (A × (X₁ × X₂)) ℂ :=
  fun p q => ∑ a, f₁ (p.1.1, a) (q.1, q.2.1) * f₂ (p.1.2, p.2) (a, q.2.2)

theorem joinPass_eq (f₁ : Matrix (X₁ × A) (A × X₁) ℂ) (f₂ : Matrix (X₂ × A) (A × X₂) ℂ) :
    joinPass f₁ f₂ = ((((1 : Matrix X₁ X₁ ℂ) ⊗ₖ f₂) *
      (f₁ ⊗ₖ (1 : Matrix X₂ X₂ ℂ)).submatrix (Equiv.prodAssoc X₁ A X₂).symm (Equiv.prodAssoc A X₁ X₂).symm)).submatrix
        (Equiv.prodAssoc X₁ X₂ A) id := by
  ext ⟨⟨ξ, η⟩, z⟩ ⟨x, ⟨ξ', η'⟩⟩
  simp only [joinPass, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ξ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single η' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  ring

/-- **The colour passing two wires side by side**, by realisable passages through each. -/
theorem realisablePassageC_join {V : ChargedWire D A} {W₁ : ChargedWire D X₁} {W₂ : ChargedWire D X₂}
    {f₁ : Matrix (X₁ × A) (A × X₁) ℂ} {f₂ : Matrix (X₂ × A) (A × X₂) ℂ}
    (h₁ : RealisablePassageC V W₁ f₁) (h₂ : RealisablePassageC V W₂ f₂) :
    RealisablePassageC V (prodC W₁ W₂) (joinPass f₁ f₂) := by
  have p1 := D.residuePalette.currentCodeMapBank_parallel h₁ W₂.unit
  have p2 := D.residuePalette.currentCodeMapBank_assocOutputRight
    (D.residuePalette.currentCodeMapBank_assocInputRight p1)
  have q1 := D.residuePalette.currentCodeMapBank_parallel W₁.unit h₂
  have s1 := D.residuePalette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ W₁.iso (orderedProductChart_isometry _ _ V.iso W₂.iso)) p2 q1
  have s2 := D.residuePalette.currentCodeMapBank_assocOutputLeft s1
  rw [joinPass_eq]
  unfold RealisablePassageC
  convert s2 using 2
  all_goals rfl

/-- **A colour wire equal to its dual passes the dual wire** by the mate of the passage. -/
theorem realisablePassageC_dual {V : ChargedWire D A} {W : ChargedWire D X₁} {f : Matrix (X₁ × A) (A × X₁) ℂ}
    (selfWord : V.word ∘ Fin.rev = V.word) (selfCur : V.dualCur = V.cur)
    (selfChart : reverseDualProbeChart V.chart = V.chart)
    (h : RealisablePassageC V W f) : RealisablePassageC V W.dual (mateMat f) := by
  have g := realisablePassageC_mate h
  unfold RealisablePassageC at g ⊢
  change mateMat f ∈ D.residuePalette.currentCodeMapBank (Fin.append (V.word ∘ Fin.rev) W.dual.word)
    (Fin.append W.dual.word (V.word ∘ Fin.rev)) (Fin.append V.dualCur W.dual.cur) (Fin.append W.dual.cur V.dualCur)
    (orderedProductChart (reverseDualProbeChart V.chart) W.dual.chart)
    (orderedProductChart W.dual.chart (reverseDualProbeChart V.chart)) at g
  rw [selfWord, selfCur, selfChart] at g
  exact g

end Generic

section Datum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

variable {X₁ X₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

theorem passMat_join (W₁ W₂ : WireType (Fin q)) :
    passMat (WireType.join W₁ W₂).L = joinPass (passMat W₁.L) (passMat W₂.L) := by
  ext ⟨⟨a₁, a₂⟩, z⟩ ⟨x, ⟨b₁, b₂⟩⟩
  simp [passMat, joinPass, WireType.join, Matrix.sum_apply]

theorem passMat_joinR (W₁ W₂ : WireType (Fin q)) :
    passMat (WireType.join W₁ W₂).R = joinPass (passMat W₁.R) (passMat W₂.R) := by
  ext ⟨⟨a₁, a₂⟩, z⟩ ⟨x, ⟨b₁, b₂⟩⟩
  simp [passMat, joinPass, WireType.join, Matrix.sum_apply]

theorem passMat_dual (W : WireType (Fin q)) : passMat W.dual.L = mateMat (passMat W.L) := by
  ext ⟨a, z⟩ ⟨x, b⟩; rfl

theorem passMat_dualR (W : WireType (Fin q)) : passMat W.dual.R = mateMat (passMat W.R) := by
  ext ⟨a, z⟩ ⟨x, b⟩; rfl

theorem passMat_passageBlock (f : Matrix (X₁ × Fin q) (Fin q × X₁) ℂ) : passMat (passageBlock f) = f := by
  ext ⟨a, z⟩ ⟨x, b⟩; rfl

variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}

/-- **The colour wire passes its own dual by the mate.** -/
theorem controlC_dual (c : CheckerboardEncoderControl D.residuePalette side colour emb) {W : ChargedWire D X₁}
    {f : Matrix (X₁ × Fin q) (Fin q × X₁) ℂ} (h : RealisablePassageC (controlCWire D c) W f) :
    RealisablePassageC (controlCWire D c) W.dual (mateMat f) :=
  realisablePassageC_dual (controlCWire_self D c).1 (controlCWire_self D c).2.1 (controlCWire_self D c).2.2 h

/-- **The empty string is passed by the identity.** -/
theorem realisablePassageC_empty [Nonempty (Fin q)] (c : CheckerboardEncoderControl D.residuePalette side colour emb)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) :
    RealisablePassageC (controlCWire D c) (emptyCWire D lc) (passMat (WireType.empty : WireType (Fin q)).L) := by
  have h := D.residuePalette.currentCodeMapBank_recastCuts (controlCWire D c).unit
    (show 1 + 0 = 1 from rfl) (show 0 + 1 = 1 by omega) (u' := Fin.append (controlCWire D c).word Fin.elim0)
    (v' := Fin.append Fin.elim0 (controlCWire D c).word) (p' := Fin.append (controlCWire D c).cur 0)
    (q' := Fin.append 0 (controlCWire D c).cur)
    (A' := orderedProductChart (controlCWire D c).chart emptyPacketChart)
    (B' := orderedProductChart emptyPacketChart (controlCWire D c).chart)
    (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl)
    (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl)
    (Equiv.prodPUnit (Fin q)) (Equiv.punitProd (Fin q)) ?_ ?_
  · unfold RealisablePassageC
    convert h using 1
    all_goals first | rfl | (refine Matrix.ext fun p p' => ?_; simp only [passMat, WireType.empty, submatrix_apply, Matrix.one_apply, Equiv.punitProd_apply, Equiv.prodPUnit_apply]; split_ifs <;> rfl)
  · ext pins x
    rw [oPC_apply]
    simp [emptyPacketChart]
  · ext pins x
    rw [oPC_apply]
    simp [emptyPacketChart]

/-- Reading a product chart at appended pins. -/
theorem oPC_append {n m : ℕ} {Y₁ Y₂ : Type} (U : Matrix (Fin n → Fin q ⊕ Fin q) Y₁ ℂ)
    (W : Matrix (Fin m → Fin q ⊕ Fin q) Y₂ ℂ) (a : Fin n → Fin q ⊕ Fin q) (b : Fin m → Fin q ⊕ Fin q) (i : Y₁)
    (j : Y₂) : orderedProductChart U W (Fin.append a b) (i, j) = U a i * W b j := by
  rw [oPC_apply]
  congr 2
  · funext k; exact Fin.append_left a b k
  · funext k; exact Fin.append_right a b k

open SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsWeightWireKap

variable {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}

/-- **The projection onto a displacement wire is realisable at the currents `0`**, read off the identity of its
frame. -/
theorem dispProj_currentBank [Nonempty (Fin q)] (V : FramedWire D (Fin q)) (M : DisplacementWire A)
    (proj : RealisableOnMatrices V (dispProj M)) :
    dispProj M ∈ D.residuePalette.currentCodeMapBank V.matricesWord V.matricesWord 0 0 V.matricesChart
      V.matricesChart := by
  obtain ⟨G, s, hs, tab⟩ := FramedWire.unit_current (dispFrame V M proj)
  have key : V.matricesChart * dispBasis M * (1 : Matrix (Fin r) (Fin r) ℂ) * (V.matricesChart * dispBasis M)ᴴ =
      V.matricesChart * dispProj M * V.matricesChartᴴ := by
    rw [dispProj, conjTranspose_mul]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  exact ⟨G, s, hs, tab.trans (congrArg _ key)⟩

/-- **The compression of a passage through the matrices of a colour wire to a displacement wire** is a realisable
passage through the frame of the displacement wire. -/
theorem realisablePassageC_compress [Nonempty (Fin q)] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {V : FramedWire D (Fin q)} {Vr : ChargedWire D Λ} (M : DisplacementWire A)
    (proj : RealisableOnMatrices V (dispProj M)) {T : Matrix ((Fin q × Fin q) × Λ) (Λ × (Fin q × Fin q)) ℂ}
    (hT : RealisablePassageC Vr V.toCharged.matrices T) :
    RealisablePassageC Vr (dispFrameC V M proj) (dispCompress T (dispBasis M)) := by
  set B := dispBasis M
  have pc := dispProj_currentBank V M proj
  have p1 := D.residuePalette.currentCodeMapBank_parallel Vr.unit pc
  have p2 := D.residuePalette.currentCodeMapBank_parallel pc Vr.unit
  unfold RealisablePassageC at hT ⊢
  rw [matrices_cur_zero] at hT
  change T ∈ D.residuePalette.currentCodeMapBank (Fin.append Vr.word V.matricesWord)
    (Fin.append V.matricesWord Vr.word) (Fin.append Vr.cur 0) (Fin.append 0 Vr.cur)
    (orderedProductChart Vr.chart V.matricesChart) (orderedProductChart V.matricesChart Vr.chart) at hT
  have s1 := D.residuePalette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ Vr.iso (matricesChart_iso V)) p1 hT
  have s2 := D.residuePalette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (matricesChart_iso V) Vr.iso) s1 p2
  have rr := StepsSquareClassWire.cbank_rechart D s2 ((1 : Matrix Λ Λ ℂ) ⊗ₖ B) (B ⊗ₖ (1 : Matrix Λ Λ ℂ))
    (M := dispCompress T B) (by
      rw [dispCompress, conjTranspose_kronecker, conjTranspose_one]
      simp only [← Matrix.mul_assoc]
      rw [← mul_kronecker_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      rw [← mul_kronecker_mul, Matrix.mul_one]
      simp only [← Matrix.mul_assoc]
      rfl)
  rw [orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker] at rr
  simp only [Matrix.mul_one] at rr
  exact rr

variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}

/-- **The composite `F_r^* F_l` at the currents `0`**: the passage of the colour of a side through the matrices
of its colour wire, read off its entry `1` at one colour. -/
theorem ownMat_currentBank [Nonempty (Fin q)] (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    RealisablePassageC (controlCWire D c) (controlWire D c).toCharged.matrices (StepsOwnPassage.ownMat (Fin q)) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
  have h := StepsOwnPassage.ownMat_bank c
  have hc : ∀ (a i : Fin q), (controlWire D c).chart (colourPin colour a) i = if i = a then 1 else 0 :=
    controlWire_colourPin D c
  have hd : (controlWire D c).dualChart = (controlWire D c).chart := controlWire_dualChart D c
  have hA : ∀ (a : Fin q × (Fin q × Fin q)) (i : Fin q × (Fin q × Fin q)),
      orderedProductChart (controlWire D c).chart (controlWire D c).matricesChart
        (Fin.append (colourPin colour a.1) (Fin.append (colourPin colour a.2.1) (colourPin colour a.2.2))) i =
      if i = a then 1 else 0 := by
    rintro ⟨a, b, b'⟩ ⟨i, j, j'⟩
    erw [oPC_append, FramedWire.matricesChart, hd, oPC_append, hc, hc, hc]
    by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : j' = b' <;> simp [h1, h2, h3]
  have hB : ∀ (a : (Fin q × Fin q) × Fin q) (i : (Fin q × Fin q) × Fin q),
      orderedProductChart (controlWire D c).matricesChart (controlWire D c).chart
        (Fin.append (Fin.append (colourPin colour a.1.1) (colourPin colour a.1.2)) (colourPin colour a.2)) i =
      if i = a then 1 else 0 := by
    rintro ⟨⟨a, b⟩, b'⟩ ⟨⟨i, j⟩, j'⟩
    erw [oPC_append, FramedWire.matricesChart, hd, oPC_append, hc, hc, hc]
    by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : j' = b' <;> simp [h1, h2, h3]
  unfold RealisablePassageC
  have z1 : Fin.append (controlCWire D c).cur (controlWire D c).toCharged.matrices.cur = 0 := by
    rw [matrices_cur_zero]; exact appendZero
  have z2 : Fin.append (controlWire D c).toCharged.matrices.cur (controlCWire D c).cur = 0 := by
    rw [matrices_cur_zero]; exact appendZero
  rw [z1, z2]
  refine current_of_neutral h
    (Fin.append (Fin.append (colourPin colour x₀) (colourPin colour x₀)) (colourPin colour x₀))
    (fun _ : Unit => Fin.append (colourPin colour x₀) (Fin.append (colourPin colour x₀) (colourPin colour x₀))) ?_
  rw [Fintype.sum_unique]
  have e := read_pins₂ _ _
    (fun a : Fin q × (Fin q × Fin q) =>
      Fin.append (colourPin colour a.1) (Fin.append (colourPin colour a.2.1) (colourPin colour a.2.2)))
    (fun a : (Fin q × Fin q) × Fin q =>
      Fin.append (Fin.append (colourPin colour a.1.1) (colourPin colour a.1.2)) (colourPin colour a.2)) hA hB
    (StepsOwnPassage.ownMat (Fin q)) ((x₀, x₀), x₀) (x₀, (x₀, x₀))
  refine e.trans ?_
  simp [StepsOwnPassage.ownMat]

variable {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}

/-- **The passage of the own colour through a displacement wire**, at the currents of its frame
(Lemma 14.17 (e)). -/
theorem passM_realisableC [Nonempty (Fin q)] (c : CheckerboardEncoderControl D.residuePalette side colour emb)
    (M : DisplacementWire A) (proj : RealisableOnMatrices (controlWire D c) (dispProj M)) :
    RealisablePassageC (controlCWire D c) (dispFrameC (controlWire D c) M proj) (StepsFromRight.passM M) := by
  have h := realisablePassageC_compress M proj (ownMat_currentBank c)
  have : CharZero D.presentation.field.K := StepsSquareRange.charZeroK D
  have hq : ((q : ℕ) : D.presentation.field.K) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos'.ne')
  have k := D.residuePalette.currentCodeMapBank_fieldSmul h hq
  rw [map_natCast] at k
  rw [StepsOwnPassage.ownPass_eq_compressed, Fintype.card_fin]
  exact k

theorem inducedPass₂_eq_joinPass {Y : Type} [Fintype Y] [DecidableEq Y] (f₁ f₂ : Matrix (Y × Fin q) (Fin q × Y) ℂ) :
    StepsOtherPassageCompressed.inducedPass₂ (passageBlock f₁) (passageBlock f₂) = joinPass f₁ (mateMat f₂) := by
  ext ⟨⟨a, b⟩, z⟩ ⟨x, ⟨a', b'⟩⟩
  simp only [StepsOtherPassageCompressed.inducedPass₂, joinPass, passageBlock, mateMat, submatrix_apply,
    transpose_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]


section Other

variable (positive : 0 < q)
  (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
    D.presentation.field.complexEmbedding)
  (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding)
  {period : ℕ} (periodPositive : 0 < period)
  (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)

include positive periodPositive leftDivides rightDivides torsion had

/-- The crossing of `C^{∘a}` as a passage of the right colour wire through the left one, at the currents `0`. -/
theorem crossing_passageC {a : ℤ} (ha : a.natAbs.Coprime period) :
    RealisablePassageC (controlCWire D rc) (controlCWire D lc) (crossing (blockMatrix D) a) := by
  have h := crossing_currentBank D positive lc periodPositive periodPositive dvd_rfl leftDivides rightDivides torsion
    torsion had ha
  unfold RealisablePassageC
  rw [show Fin.append (controlCWire D rc).cur (controlCWire D lc).cur = 0 from appendZero,
    show Fin.append (controlCWire D lc).cur (controlCWire D rc).cur = 0 from appendZero]
  exact h

/-- **The passage of the right colour through a displacement wire of the left side**, formed with the exponents
`u, u'`, at the currents of its frame (Lemma 14.17 (f)). -/
theorem compressionPass_realisableC {u u' : ℤ} (hu : u.natAbs.Coprime period) (hu' : u'.natAbs.Coprime period)
    [Nonempty (Fin q)] (M : DisplacementWire A) (proj : RealisableOnMatrices (controlWire D lc) (dispProj M)) :
    RealisablePassageC (controlCWire D rc) (dispFrameC (controlWire D lc) M proj)
      (StepsOtherPassageCompressed.compressionPass M (blockMatrix D) u u') := by
  have c1 := crossing_passageC positive lc rc periodPositive leftDivides rightDivides torsion had hu
  have c2 := controlC_dual rc (crossing_passageC positive lc rc periodPositive leftDivides rightDivides torsion had hu')
  have j := realisablePassageC_join c1 c2
  rw [← inducedPass₂_eq_joinPass] at j
  have hc := realisablePassageC_compress (V := controlWire D lc) M proj (T := _) j
  have e1 : passageBlock (crossing (blockMatrix D) u) = StepsOtherColour.Pp (blockMatrix D) u u :=
    funext fun yh => funext fun y => StepsOtherPassageCompressed.passageBlock_crossing _ u yh y
  have e2 : passageBlock (crossing (blockMatrix D) u') = StepsOtherColour.Pp (blockMatrix D) u' u' :=
    funext fun yh => funext fun y => StepsOtherPassageCompressed.passageBlock_crossing _ u' yh y
  rw [e1, e2, StepsOtherPassageCompressed.dispCompress_eq_compressionPass] at hc
  exact hc

/-- **The passage of the left colour through a displacement wire of the right side**, formed with the exponents
`u, u'` of `Cᵀ`, at the currents of its frame. -/
theorem compressionPass_realisableC_right {u u' : ℤ} (hu : u.natAbs.Coprime period)
    (hu' : u'.natAbs.Coprime period) [Nonempty (Fin q)] (M : DisplacementWire A)
    (proj : RealisableOnMatrices (controlWire D rc) (dispProj M)) :
    RealisablePassageC (controlCWire D lc) (dispFrameC (controlWire D rc) M proj)
      (StepsOtherPassageCompressed.compressionPass M (blockMatrix D)ᵀ u u') := by
  have hn : ∀ a : ℤ, a.natAbs.Coprime period → (-a).natAbs.Coprime period := fun a ha => by rwa [Int.natAbs_neg]
  have adj : ∀ a : ℤ, a.natAbs.Coprime period →
      RealisablePassageC (controlCWire D lc) (controlCWire D rc) (crossing (blockMatrix D) (-a))ᴴ := fun a ha =>
    D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate lc.compatible
      (crossing_passageC positive lc rc periodPositive leftDivides rightDivides torsion had (hn a ha))
  have j := realisablePassageC_join (adj u hu) (controlC_dual lc (adj u' hu'))
  rw [← inducedPass₂_eq_joinPass] at j
  have hc := realisablePassageC_compress (V := controlWire D rc) M proj (T := _) j
  have hneg : ∀ a : ℤ, ∀ x y, StepsRuns.pw (blockMatrix D)ᵀ (-(-a)) x y = star (StepsRuns.pw (blockMatrix D)ᵀ (-a) x y) :=
    fun a x y => by
      rw [neg_neg]
      show StepsRuns.pw (blockMatrix D) a y x = star (StepsRuns.pw (blockMatrix D) (-a) y x)
      rw [StepsWeightRealisable.pw_neg D had a y x, star_star]
  have e : ∀ a : ℤ, passageBlock (crossing (blockMatrix D) (-a))ᴴ = StepsOtherColour.Pp (blockMatrix D)ᵀ a a :=
    fun a => funext fun x' => funext fun y => by
      rw [StepsOtherPassageRealisable.passageBlock_crossing_adj, ← StepsOtherPassageCompressed.Pp_neg (hneg a),
        neg_neg]
  rw [e u, e u', StepsOtherPassageCompressed.dispCompress_eq_compressionPass] at hc
  exact hc

end Other


/-! ## Every string of a framed wire system -/

section Strings

variable {S : WireSystem (blockMatrix D)} (Fr : S.Framing D) [Nonempty (Fin q)]
  (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
    D.presentation.field.complexEmbedding)
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

/-- **The colour of a side passes every string of the system** with the blocks `P_{zx}[𝕐]`, if it passes every
base wire type so. -/
theorem str_passL (base : ∀ t, RealisablePassageC (controlCWire D c) (Fr.frame t) (passMat (S.type t).L)) :
    ∀ s : Str S.T, RealisablePassageC (controlCWire D c) (Str.frame Fr lc s) (passMat s.wt.L) := by
  have hp : ∀ p : S.T × Bool, RealisablePassageC (controlCWire D c) (Fr.frameOf p) (passMat (S.wt p).L) := by
    rintro ⟨t, b⟩
    cases b
    · exact base t
    · have h := controlC_dual c (base t)
      rw [← passMat_dual] at h
      exact h
  have hl : ∀ l : List (S.T × Bool), RealisablePassageC (controlCWire D c) (listFrame Fr lc l)
      (passMat (S.wire l).L) := by
    intro l
    induction l with
    | nil => exact realisablePassageC_empty c lc
    | cons p ps ih =>
      cases ps with
      | nil => exact hp p
      | cons p' ps' =>
        have h := realisablePassageC_join (hp p) ih
        rw [← passMat_join] at h
        exact h
  intro s
  induction s with
  | nil => exact realisablePassageC_empty c lc
  | lst l => exact hl l
  | cat a b iha ihb =>
    have h := realisablePassageC_join iha ihb
    rw [← passMat_join] at h
    exact h
  | dual a ih =>
    have h := controlC_dual c ih
    rw [← passMat_dual] at h
    exact h

/-- **The colour of a side passes every string of the system** with the blocks `P'_{ŷy}[𝕐]`, if it passes every
base wire type so. -/
theorem str_passR (base : ∀ t, RealisablePassageC (controlCWire D c) (Fr.frame t) (passMat (S.type t).R)) :
    ∀ s : Str S.T, RealisablePassageC (controlCWire D c) (Str.frame Fr lc s) (passMat s.wt.R) := by
  have hp : ∀ p : S.T × Bool, RealisablePassageC (controlCWire D c) (Fr.frameOf p) (passMat (S.wt p).R) := by
    rintro ⟨t, b⟩
    cases b
    · exact base t
    · have h := controlC_dual c (base t)
      rw [← passMat_dualR] at h
      exact h
  have hl : ∀ l : List (S.T × Bool), RealisablePassageC (controlCWire D c) (listFrame Fr lc l)
      (passMat (S.wire l).R) := by
    intro l
    induction l with
    | nil =>
      have h := realisablePassageC_empty c lc
      exact h
    | cons p ps ih =>
      cases ps with
      | nil => exact hp p
      | cons p' ps' =>
        have h := realisablePassageC_join (hp p) ih
        rw [← passMat_joinR] at h
        exact h
  intro s
  induction s with
  | nil => exact realisablePassageC_empty c lc
  | lst l => exact hl l
  | cat a b iha ihb =>
    have h := realisablePassageC_join iha ihb
    rw [← passMat_joinR] at h
    exact h
  | dual a ih =>
    have h := controlC_dual c ih
    rw [← passMat_dualR] at h
    exact h

end Strings

/-! ## The strings of the weights -/

section Chains

open SymPlGH.Paper.StepsSquareRange

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {Q : SquareClasses (blockMatrix D) Cl}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  {top : WireType (Fin q)} (FW : ChargedWire D Cl) (FM : ChargedWire D top.X)

theorem chainL_passL (hW : ∀ e, RealisablePassageC (controlCWire D c) FW (passMat (Q.Lsq e)))
    (hT : RealisablePassageC (controlCWire D c) FM (passMat top.L)) :
    ∀ (k : ℕ) (e : ℤ), RealisablePassageC (controlCWire D c) (StepsEntranceBoxes.chainFrameL Q FW FM e k)
      (passMat (chainL Q e k top).L) := by
  intro k
  induction k with
  | zero => intro e; exact hT
  | succ k ih =>
    intro e
    have h := realisablePassageC_join (hW e) (ih (e - 2))
    show RealisablePassageC (controlCWire D c) (prodC FW (StepsEntranceBoxes.chainFrameL Q FW FM (e - 2) k))
      (passMat (WireType.join (sqType Q e) (chainL Q (e - 2) k top)).L)
    rw [passMat_join]
    exact h

theorem chainL_passR (hW : ∀ e, RealisablePassageC (controlCWire D c) FW (passMat (Q.Rsq e)))
    (hT : RealisablePassageC (controlCWire D c) FM (passMat top.R)) :
    ∀ (k : ℕ) (e : ℤ), RealisablePassageC (controlCWire D c) (StepsEntranceBoxes.chainFrameL Q FW FM e k)
      (passMat (chainL Q e k top).R) := by
  intro k
  induction k with
  | zero => intro e; exact hT
  | succ k ih =>
    intro e
    have h := realisablePassageC_join (hW e) (ih (e - 2))
    show RealisablePassageC (controlCWire D c) (prodC FW (StepsEntranceBoxes.chainFrameL Q FW FM (e - 2) k))
      (passMat (WireType.join (sqType Q e) (chainL Q (e - 2) k top)).R)
    rw [passMat_joinR]
    exact h

theorem chainR_passL (hW : ∀ e, RealisablePassageC (controlCWire D c) FW (passMat (Q.Lsq e)))
    (hT : RealisablePassageC (controlCWire D c) FM (passMat top.L)) :
    ∀ (k : ℕ) (e : ℤ), RealisablePassageC (controlCWire D c) (StepsEntranceBoxes.chainFrameR Q FW FM e k)
      (passMat (chainR Q e k top).L) := by
  intro k
  induction k with
  | zero => intro e; exact hT
  | succ k ih =>
    intro e
    have hd := controlC_dual c (hW e)
    have h := realisablePassageC_join hd (ih (e + 2))
    show RealisablePassageC (controlCWire D c) (prodC FW.dual (StepsEntranceBoxes.chainFrameR Q FW FM (e + 2) k))
      (passMat (WireType.join (sqType Q e).dual (chainR Q (e + 2) k top)).L)
    rw [passMat_join, passMat_dual]
    exact h

theorem chainR_passR (hW : ∀ e, RealisablePassageC (controlCWire D c) FW (passMat (Q.Rsq e)))
    (hT : RealisablePassageC (controlCWire D c) FM (passMat top.R)) :
    ∀ (k : ℕ) (e : ℤ), RealisablePassageC (controlCWire D c) (StepsEntranceBoxes.chainFrameR Q FW FM e k)
      (passMat (chainR Q e k top).R) := by
  intro k
  induction k with
  | zero => intro e; exact hT
  | succ k ih =>
    intro e
    have hd := controlC_dual c (hW e)
    have h := realisablePassageC_join hd (ih (e + 2))
    show RealisablePassageC (controlCWire D c) (prodC FW.dual (StepsEntranceBoxes.chainFrameR Q FW FM (e + 2) k))
      (passMat (WireType.join (sqType Q e).dual (chainR Q (e + 2) k top)).R)
    rw [passMat_joinR, passMat_dualR]
    exact h

end Chains

/-! ## The wire system of Lemma 14.19 -/

theorem odd_neg_one : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩

section System

open SymPlGH.Paper.StepsSystemHolds SymPlGH.Paper.StepsSquareRange

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {Q : SquareClasses (blockMatrix D) Cl} {WL WR : Type}
  [Fintype WL] [Fintype WR] {jL : WL → ℕ} {jR : WR → ℕ} {I : SystemInputs (blockMatrix D) Q jL jR}
  (F : FrameInputs D I) {period : ℕ} (periodPositive : 0 < period)
  (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period)

include periodPositive leftDivides rightDivides torsion had

theorem square_passL (e : ℤ) : RealisablePassageC (controlCWire D F.lc) F.FW (passMat (Q.Lsq e)) := by
  have h := passL_realisable D F.positive periodPositive leftDivides rightDivides torsion had F.lc Q e
  have b : passageBlock (passL D periodPositive Q e) = Q.Lsq e :=
    funext fun z => funext fun x => passL_block D F.positive periodPositive torsion Q e z x
  rw [← passMat_passageBlock (passL D periodPositive Q e), b] at h
  exact h

theorem square_passR (e : ℤ) : RealisablePassageC (controlCWire D F.lcR) F.FW (passMat (Q.Rsq e)) := by
  have h := passR_realisable D F.positive periodPositive leftDivides rightDivides torsion had F.lc F.lcR Q e
  have b : passageBlock (passR D periodPositive Q e) = Q.Rsq e :=
    funext fun z => funext fun x => passR_block D F.positive periodPositive torsion Q e z x
  rw [← passMat_passageBlock (passR D periodPositive Q e), b] at h
  exact h

include cop

/-- **The left colour passes every base wire type of the system** by a realisable passage. -/
theorem system_baseL (t : I.system.T) :
    RealisablePassageC (controlCWire D F.lc) ((framing F).frame t) (passMat (I.system.type t).L) := by
  have := I.hne
  have pos := F.positive
  match t with
  | Sum.inl false =>
    have h := realisablePassageC_join (square_passL F periodPositive leftDivides rightDivides torsion had 1)
      (compressionPass_realisableC_right pos F.lc F.lcR periodPositive leftDivides rightDivides torsion had
        (cop 1 odd_one) (cop (-1) odd_neg_one) I.NR F.projNR)
    show RealisablePassageC _ (prodC F.FW F.FNR) (passMat (WireType.join (sqType Q 1) (dispTypeR I.NR (blockMatrix D) 1 (-1))).L)
    rw [passMat_join]
    exact h
  | Sum.inl true =>
    have h := realisablePassageC_join (square_passL F periodPositive leftDivides rightDivides torsion had 1)
      (passM_realisableC F.lc I.NL F.projNL)
    show RealisablePassageC _ (prodC F.FW F.FNL) (passMat (WireType.join (sqType Q 1) (dispType I.NL (blockMatrix D) (-1) 1)).L)
    rw [passMat_join]
    exact h
  | Sum.inr (Sum.inl (Sum.inl w)) =>
    have hT := compressionPass_realisableC_right pos F.lc F.lcR periodPositive leftDivides rightDivides torsion
      had (cop (2 * jL w - 1) ⟨(jL w : ℤ) - 1, by ring⟩) (cop (-1) odd_neg_one) (I.ML w) (F.projML w)
    exact chainL_passL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) F.lc F.FW (F.FML w) (square_passL F periodPositive leftDivides rightDivides torsion had)
      hT (jL w) 1
  | Sum.inr (Sum.inl (Sum.inr w)) =>
    have hT := passM_realisableC F.lc (I.MR w) (F.projMR w)
    exact chainR_passL (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) F.lc F.FW (F.FMR w) (square_passL F periodPositive leftDivides rightDivides torsion had)
      hT (jR w) 3
  | Sum.inr (Sum.inr (Sum.inl i)) =>
    have hT := passM_realisableC F.lc (I.DL i) (F.projDL i)
    exact hT
  | Sum.inr (Sum.inr (Sum.inr i)) =>
    have hT := compressionPass_realisableC_right pos F.lc F.lcR periodPositive leftDivides rightDivides torsion
      had (cop (-1) odd_neg_one) (cop (-1) odd_neg_one) (I.DR i) (F.projDR i)
    exact hT

/-- **The right colour passes every base wire type of the system** by a realisable passage. -/
theorem system_baseR (t : I.system.T) :
    RealisablePassageC (controlCWire D F.lcR) ((framing F).frame t) (passMat (I.system.type t).R) := by
  have := I.hne
  have pos := F.positive
  match t with
  | Sum.inl false =>
    have h := realisablePassageC_join (square_passR F periodPositive leftDivides rightDivides torsion had 1)
      (passM_realisableC F.lcR I.NR F.projNR)
    show RealisablePassageC _ (prodC F.FW F.FNR) (passMat (WireType.join (sqType Q 1) (dispTypeR I.NR (blockMatrix D) 1 (-1))).R)
    rw [passMat_joinR]
    exact h
  | Sum.inl true =>
    have h := realisablePassageC_join (square_passR F periodPositive leftDivides rightDivides torsion had 1)
      (compressionPass_realisableC pos F.lc F.lcR periodPositive leftDivides rightDivides torsion had
        (cop (-1) odd_neg_one) (cop 1 odd_one) I.NL F.projNL)
    show RealisablePassageC _ (prodC F.FW F.FNL) (passMat (WireType.join (sqType Q 1) (dispType I.NL (blockMatrix D) (-1) 1)).R)
    rw [passMat_joinR]
    exact h
  | Sum.inr (Sum.inl (Sum.inl w)) =>
    have hT := passM_realisableC F.lcR (I.ML w) (F.projML w)
    exact chainL_passR (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) F.lcR F.FW (F.FML w) (square_passR F periodPositive leftDivides rightDivides torsion had)
      hT (jL w) 1
  | Sum.inr (Sum.inl (Sum.inr w)) =>
    have hT := compressionPass_realisableC pos F.lc F.lcR periodPositive leftDivides rightDivides torsion had
      (cop (3 + 2 * jR w - 2) ⟨(jR w : ℤ), by ring⟩) (cop 1 odd_one) (I.MR w) (F.projMR w)
    exact chainR_passR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) F.lcR F.FW (F.FMR w) (square_passR F periodPositive leftDivides rightDivides torsion had)
      hT (jR w) 3
  | Sum.inr (Sum.inr (Sum.inl i)) =>
    have hT := compressionPass_realisableC pos F.lc F.lcR periodPositive leftDivides rightDivides torsion had
      (cop 1 odd_one) (cop 1 odd_one) (I.DL i) (F.projDL i)
    exact hT
  | Sum.inr (Sum.inr (Sum.inr i)) =>
    have hT := passM_realisableC F.lcR (I.DR i) (F.projDR i)
    exact hT

/-- **The left colour passes every string of the system of Lemma 14.19** by a realisable passage with the blocks
`P_{zx}[𝕐]`. -/
theorem system_passL [Nonempty (Fin q)] : ∀ s : Str I.system.T,
    RealisablePassageC (controlCWire D F.lc) (Str.frame (framing F) F.lc s) (passMat s.wt.L) := by
  exact str_passL (framing F) F.lc F.lc
    (system_baseL F periodPositive leftDivides rightDivides torsion had cop)

/-- **The right colour passes every string of the system of Lemma 14.19** by a realisable passage with the blocks
`P'_{ŷy}[𝕐]`. -/
theorem system_passR [Nonempty (Fin q)] : ∀ s : Str I.system.T,
    RealisablePassageC (controlCWire D F.lcR) (Str.frame (framing F) F.lc s) (passMat s.wt.R) := by
  exact str_passR (framing F) F.lc F.lcR
    (system_baseR F periodPositive leftDivides rightDivides torsion had cop)

end System

/-! ## The blocks of the passages -/

section Blocks

theorem passageBlocks_of_array {X : Type} [Fintype X] [DecidableEq X] {L : Fin q → Fin q → Matrix X X ℂ}
    (h : StepsSquareRange.PassageArray L) : StepsChannelBridge.PassageBlocks L :=
  ⟨h.herm, fun z x => by rw [h.row z x x, ite_eq_left_iff.mpr (fun h => absurd rfl h)], h.rowSum, h.colSum⟩

variable {S : WireSystem (blockMatrix D)}

/-- **Every string of a wire system is passed by both colours** (W2 for strings). -/
theorem str_isPassed : ∀ s : Str S.T, s.wt.IsPassed := by
  have hp : ∀ p : S.T × Bool, (S.wt p).IsPassed := by
    rintro ⟨t, b⟩
    cases b
    · exact S.W2 t
    · exact WireType.isPassed_dual (S.W2 t)
  have hl : ∀ l : List (S.T × Bool), (S.wire l).IsPassed := by
    intro l
    induction l with
    | nil => exact WireType.isPassed_empty
    | cons p ps ih =>
      cases ps with
      | nil => exact hp p
      | cons p' ps' => exact WireType.isPassed_join (hp p) ih
  intro s
  induction s with
  | nil => exact WireType.isPassed_empty
  | lst l => exact hl l
  | cat a b iha ihb => exact WireType.isPassed_join iha ihb
  | dual a ih => exact WireType.isPassed_dual ih

/-- The blocks `P_{zx}[𝕐]` of the passage of the left colour through a string. -/
theorem str_blocksL (s : Str S.T) : StepsChannelBridge.PassageBlocks (passageBlock (passMat s.wt.L)) :=
  passageBlocks_of_array (str_isPassed s).1

/-- The blocks `P'_{ŷy}[𝕐]` of the passage of the right colour through a string. -/
theorem str_blocksR (s : Str S.T) : StepsChannelBridge.PassageBlocks (passageBlock (passMat s.wt.R)) :=
  passageBlocks_of_array (str_isPassed s).2

end Blocks

end Datum

end SymPlGH.Paper.StepsSystemBV
