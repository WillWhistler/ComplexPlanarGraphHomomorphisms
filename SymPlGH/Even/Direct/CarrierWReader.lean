module

public import SymPlGH.Even.Direct.CarrierLetterReader
public import SymPlGH.Even.Direct.CarrierMaximalCodePassage
public import SymPlGH.Even.Direct.EntranceExchanges
public import SymPlGH.Even.Direct.RailCarrier
public import SymPlGH.Problem.Original.OriginalRightNeutralCarryReader
public import SymPlGH.Problem.NativeRight.NativeRightEntranceClassCoupons
public import SymPlGH.Problem.Native.NativeClassCopyPayment
public import SymPlGH.Problem.Marked.MarkedBendTail
public import SymPlGH.Problem.NativePacket.NativePacketPaidBend
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint
public import SymPlGH.Problem.Native.NativeCounterAnchorWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The class reader of a right carrier

Lemmas 13.12, 13.19 and 14.24: on a right carrier
`W` the action of the class code `D_R` is the restriction of the coordinate product
`m_D : D_R ⊗ W → W`, an actual map, and `θ(e_J) = E_J` is its curry through the duality of `W`
(Lemma 14.24). With the passages of `Q_R`, `Q_L` Corollary 13.8 and of `D_R` (the class passage
`τ`) through `W`, the cable of every passage restricts to `θ` as the crossing of the code family, so
`E_J` is a reader of every carrier of the family on `W` with these passages.

* `PaidMap.backInputBend`: the last input of a paid map bent to the end of its output.
* `PaidMap.ofRetypedTensorLeft`: a paid map read on the original currents of its first output factor.
* `carrierClassReaderIn`, `carrierClassReaderOut`: the reader `θ` of `W`, placed, and its adjoint.
* `carrierPass`: the passages of `Q_R`, `Q_L` Corollary 13.8 and `D_R` (`τ`) through `W`, with their paid
  maps, magic blocks, point flips and matched diagonal (`carrierPass_right`, `_left`, `_classCode`). The
  passages of `Q_R`, `Q_L` are the restrictions of the cables of the physical passages (`carrierPass_right_cable`,
  `carrierPass_left_cable`), and `τ` is the class restriction of the passage of `A_R` (`carrierPass_classCode_eq`).
* `carrierClassRestrict`: `c_t (I ⊗ θ) = (θ ⊗ I) C_{t D_R}` for the three codes.
* `carrierClassReader`: the reader of a carrier of the code family on `W` by `D_R`.
* `paidClassMergeOfLength`, `dual_chart_of_class`: the coordinate product on the dual carrier cut.
* `carrierDualClassReaderIn`, `carrierDualClassRestrict`, `carrierDualClassReader`,
  `carrierMateClassReader`: the same for the mate carrier `W^v`, whose passages are the opposite
  passages, paid through the dual cut (`genuineProbeMate`).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {u : Fin a → Bool} {w : Fin b → Bool} {v : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}

theorem orderedProductChart_append {m n : ℕ} {U V : Type}
    (J : Matrix (Fin m → Fin l ⊕ Fin r) U ℂ) (K : Matrix (Fin n → Fin l ⊕ Fin r) V ℂ)
    (x : Fin m → Fin l ⊕ Fin r) (y : Fin n → Fin l ⊕ Fin r) (i : U) (j : V) :
    orderedProductChart J K (Fin.append x y) (i, j) = J x i * K y j := by
  change (J ⊗ₖ K) ((Fin.appendEquiv m n).symm ((Fin.appendEquiv m n) (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

private theorem sum_three_rotate {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (g : γ → α → β → ℂ) :
    ∑ y, ∑ a, ∑ b, g y a b = ∑ a, ∑ b, ∑ y, g y a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 1600000 in
/-- **The last input bent to the end of the output** (Lemma 14.24: the curry of a map through the
duality of its last input): the same paid rectangle `bendTail`, with the bent factor on the dual cut. -/
def backInputBend {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed w q Y}
    {C : NativePacketCut R embed v s Z} {f : Matrix Z (X × Y) ℂ} (F : (A.tensor B).PaidMap C f) :
    A.PaidMap (C.tensor B.dual) (Matrix.of fun (zy : Z × Y) x => f zy.1 (x, zy.2)) where
  placed := F.placed.bendTail
  scale := F.scale
  read := by
    have gauge : A.multiplier (C.tensor B.dual) F.scale = (A.tensor B).multiplier C F.scale := by
      change embed (F.scale : P.field.K) * ((C.gauge * B.gauge⁻¹ / A.gauge : ℂˣ) : ℂ) =
        embed (F.scale : P.field.K) * ((C.gauge / (A.gauge * B.gauge) : ℂˣ) : ℂ)
      congr 2
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    rw [gauge]
    ext y x
    obtain ⟨⟨out, bentRev⟩, rfl⟩ := (Fin.appendEquiv c b).surjective y
    let bent := bentRev ∘ Fin.rev
    have readBent : bent ∘ Fin.rev = bentRev := by
      funext i
      simp only [bent, Function.comp_apply, Fin.rev_rev]
    change embed (F.placed.bendTail.table (Fin.append out bentRev) x) = _
    rw [← readBent, F.placed.table_bendTail x out bent]
    have original := congrFun (congrFun F.read out) (Fin.append x bent)
    rw [Matrix.map_apply] at original
    rw [original]
    simp only [Matrix.smul_apply, smul_eq_mul]
    apply congrArg ((A.tensor B).multiplier C F.scale * ·)
    change (C.chart * f * (orderedProductChart A.chart B.chart)ᴴ) out (Fin.append x bent) =
      (orderedProductChart C.chart (reverseDualProbeChart B.chart) *
        (Matrix.of fun (zy : Z × Y) x => f zy.1 (x, zy.2)) * A.chartᴴ) (Fin.append out (bent ∘ Fin.rev)) x
    have dualRead (j : Y) : reverseDualProbeChart B.chart (bent ∘ Fin.rev) j = star (B.chart bent j) := by
      change star (B.chart ((bent ∘ Fin.rev) ∘ Fin.rev) j) = _
      congr 2
      funext i
      simp only [Function.comp_apply, Fin.rev_rev]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      orderedProductChart_append, dualRead, star_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A paid map read on the original currents of the first factor of its output. -/
def ofRetypedTensorLeft {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed w q Y}
    {C : NativePacketCut R embed v s Z} {q' : Fin b → R.PortCurrent} {h : q = q'} {f : Matrix (Y × Z) X ℂ}
    (F : A.PaidMap ((B.retypeCurrents h).tensor C) f) : A.PaidMap (B.tensor C) f := by
  subst h
  exact F

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

namespace SymPlGH.TwoSorted.NativePacketCut

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X : Type} [Fintype X] [DecidableEq X] {u : Fin a → Bool} {p : Fin a → R.PortCurrent}

/-- The squared gauge of a cut whose gauge is the balanced length of `n` coordinates. -/
def squaredGaugeOfBalanced (A : NativePacketCut R embed u p X) (n : ℕ) (positive : 0 < n)
    (length : (A.gauge : ℂ) = SymPlGH.CopyPartition.balancedCopyScale n) : A.SquaredGauge where
  factor := Units.mk0 (n : P.field.K) (by
    intro zero
    have castZero := congrArg embed zero
    rw [map_natCast, map_zero] at castZero
    exact (Nat.cast_ne_zero.mpr positive.ne') castZero)
  read := by
    change embed (n : P.field.K) = star (A.gauge : ℂ) * (A.gauge : ℂ)
    rw [length, SymPlGH.CopyPartition.balancedCopyScale_star, SymPlGH.CopyPartition.balancedCopyScale_sq,
      map_natCast]

end SymPlGH.TwoSorted.NativePacketCut

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod) (tag : RightCarryLabel period phasePeriod)

/-- The class of a fine colour of the right carriers. -/
abbrev carrierFine := FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- The phase of the carrier of a tag on its fine colours. -/
abbrev carrierPhase (x : Fin q) : ℂ :=
  (D.presentation.field.complexEmbedding
    (fieldReaderPhase DR.control.conjugate (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
      q x)) ^ tag.power.val

/-- The chart of the cut of the carrier packet, written as a pin chart times a phased class chart. -/
theorem carrierCut_chart :
    (C.packetAt DL.control tag).val.cut.chart =
      physicalPinChart (singleHostNumbering (rightCarryColour q q)) *
        phasedClassChart (fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))
          C.fine.width (carrierPhase D DR tag) := by
  rw [(C.packetAt DL.control tag).property, C.cut_chart]

/-- The gauge of the cut of the carrier packet is the balanced copy scale of the fine width. -/
theorem carrierCut_gauge :
    ((C.packetAt DL.control tag).val.cut.gauge : ℂ) = balancedCopyScale C.fine.width := by
  rw [(C.packetAt DL.control tag).property]
  rfl

/-- The chart of the class reader cut, written as a pin chart times a phased class chart. -/
theorem classReaderCut_chart :
    (C.originalNeutralCarryReader DL.control tag).chart =
      physicalPinChart (singleHostNumbering (rightCarryColour q q)) *
        phasedClassChart (fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))
          C.fine.width (fun _ => 1) := by
  rw [FramedProductData.RightEntranceCarriers.originalNeutralCarryReader_chart]
  exact congrArg (_ * ·) (D.neutralChart_rightCarryChartForControl DR C _ _)

/-- The gauge of the class reader cut is the balanced copy scale of the fine width. -/
theorem classReaderCut_gauge :
    ((C.originalNeutralCarryReader DL.control tag).gauge : ℂ) = balancedCopyScale C.fine.width := by
  rw [FramedProductData.RightEntranceCarriers.originalNeutralCarryReader, NativePacketCut.retypeCurrents_gauge,
    (C.packetAt DL.control (FramedProductData.RightEntranceCarriers.neutralLabelAt tag)).property]
  rfl

/-- The carrier current is the same current with zero added. -/
theorem carrierCurrent_zero_add :
    (fun _ : Fin 1 => -((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent)) =
      (fun _ : Fin 1 => 0 + -((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent)) := by
  funext _
  rw [zero_add]

/-- The coordinate product `m_D : D_R ⊗ W → W` on the three original cuts (Lemma 14.24). -/
theorem classReaderCharts :
    NativePacketCut.CommonClassProductCharts (colour := rightCarryColour q q)
      (C.originalNeutralCarryReader DL.control tag) (C.packetAt DL.control tag).val.cut
      ((C.packetAt DL.control tag).val.cut.retypeCurrents (carrierCurrent_zero_add D tag))
      (fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) C.fine.width
      (fun _ => 1) (carrierPhase D DR tag) := by
  refine ⟨classReaderCut_chart D DL DR C tag, carrierCut_chart D DL DR C tag, ?_,
    classReaderCut_gauge D DL DR C tag, carrierCut_gauge D DL DR C tag, ?_, C.fine.width_pos⟩
  · rw [NativePacketCut.retypeCurrents_chart, carrierCut_chart]
    simp only [one_mul]
  · rw [NativePacketCut.retypeCurrents_gauge]
    exact carrierCut_gauge D DL DR C tag

/-- The bent copy matrix is the diagonal reader. -/
theorem bentCopy_eq_diagonalReader :
    (Matrix.of fun (zy : carrierFine D DR × carrierFine D DR) (x : carrierFine D DR) =>
      (coordinateCopy (C := carrierFine D DR))ᴴ zy.1 (x, zy.2)) =
      diagonalReaderOf (Equiv.refl (carrierFine D DR)) := by
  ext ⟨z, y⟩ x
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply, coordinateCopy, diagonalReaderOf, Equiv.refl_apply]
  aesop

/-- **The reader of the carrier, placed** (Section 13): `θ(e_J) = E_J` is the curry of the
coordinate product through the duality of `W`, a paid map from the class code cut to the doubled
carrier cut. -/
def carrierClassReaderIn :
    (C.originalNeutralCarryReader DL.control tag).PaidMap
      ((C.packetAt DL.control tag).val.cut.tensor (C.packetAt DL.control tag).val.cut.dual)
      (diagonalReaderOf (Equiv.refl (carrierFine D DR))) :=
  bentCopy_eq_diagonalReader D DR ▸ NativePacketCut.PaidMap.ofRetypedTensorLeft
    (NativePacketCut.PaidMap.backInputBend
      (NativePacketCut.paidClassMerge (classReaderCharts D DL DR C tag)
        (rightCarryColour_complete q q)))

/-- The squared gauge ratio of the reader. -/
def carrierClassReaderGauge : D.presentation.field.Kˣ :=
  ((((C.packetAt DL.control tag).val.cut.squaredGaugeOfBalanced C.fine.width C.fine.width_pos
      (carrierCut_gauge D DL DR C tag)).tensor
    ((C.packetAt DL.control tag).val.cut.squaredGaugeOfBalanced C.fine.width C.fine.width_pos
      (carrierCut_gauge D DL DR C tag)).dual).factor /
    ((C.originalNeutralCarryReader DL.control tag).squaredGaugeOfBalanced C.fine.width C.fine.width_pos
      (classReaderCut_gauge D DL DR C tag)).factor)

/-- **The adjoint reader, placed**: `θ*` from the doubled carrier cut to the class code cut. -/
def carrierClassReaderOut :
    ((C.packetAt DL.control tag).val.cut.tensor (C.packetAt DL.control tag).val.cut.dual).PaidMap
      (C.originalNeutralCarryReader DL.control tag) (diagonalReaderOf (Equiv.refl (carrierFine D DR)))ᴴ :=
  (carrierClassReaderIn D DL DR C tag).adjointOfGauge DR.control.mirror DR.control.conjugate
    DR.control.compatible DR.control.edge DR.control.left DR.control.right
    (carrierClassReaderGauge D DL DR C tag)
    (NativePacketCut.SquaredGauge.ratio_read _ _)

end SymPlGH.Record.Direct

namespace SymPlGH.TwoSorted

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {u : Fin a → Bool} {v : Fin b → Bool}

/-- A placed exchange read on equal charts. -/
def NativeProbeExchange.rechart {J J' : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}
    {K K' : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} (X : NativeProbeExchange R emb u v J K) (hJ : J = J')
    (hK : K = K') : NativeProbeExchange R emb u v J' K' := by
  subst hJ hK
  exact X

/-- Recharting a probe exchange along equalities of its data keeps the exchange. -/
theorem NativeProbeExchange.rechart_exchange {J J' : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}
    {K K' : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} (X : NativeProbeExchange R emb u v J K) (hJ : J = J')
    (hK : K = K') : (X.rechart hJ hK).exchange = X.exchange := by
  subst hJ hK
  rfl

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I U X Y : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {t : Fin b → D.residuePalette.PortCurrent}

/-- **The cable restricts to the reader as a given crossing** (Section 13): the restriction is the
placed exchange `S` agreeing with it at one anchor per colour, so the cable of `f` carries `θ` through
the matrix of `S`. -/
theorem cable_restricts_of_anchor
    {Q : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u 0 U}
    {L : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v t X}
    {Dc : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding w 0 Y}
    {f : Matrix (X × U) (U × X) ℂ} {θ : Matrix (X × X) Y ℂ}
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (F : (Q.tensor L).PaidMap (L.tensor Q) f) (blocks : CheckerboardBlockProjections f)
    (θIn : Dc.PaidMap (L.tensor L.dual) θ) (θOut : (L.tensor L.dual).PaidMap Dc θᴴ)
    (θiso : θᴴ * θ = 1) (unitD : θ *ᵥ (fun _ => 1) = entries (1 : Matrix X X ℂ))
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (S : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding u w Q.chart Dc.chart)
    (code : NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side u Q.chart)
    (anchor : Y → U)
    (agree : ∀ d, readerRestriction f θ *ᵥ (Pi.single (anchor d, d) 1 : U × Y → ℂ) =
      S.exchange *ᵥ (Pi.single (anchor d, d) 1 : U × Y → ℂ))
    {M : Matrix (Y × U) (U × Y) ℂ} (hS : S.exchange = M) :
    mixedProbePassage f f * ((1 : Matrix U U ℂ) ⊗ₖ θ) = (θ ⊗ₖ (1 : Matrix U U ℂ)) * M := by
  rw [← hS, ← D.readerRestriction_eq_exchange control F blocks θIn θOut θiso unitD finite S code anchor agree]
  exact D.cable_restricts_to_reader control F blocks θIn θOut θiso unitD finite

end SymPlGH.TwoSorted.FramedProductData

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod) (tag : RightCarryLabel period phasePeriod)

/-- The fine type of the carrier is nonempty. -/
instance carrierFine_nonempty : Nonempty (carrierFine D DR) :=
  ⟨fieldReaderClass _ (Classical.arbitrary _)⟩

/-- **The passage of `Q_R` through the carrier is the restriction of the cable of the physical passage**
(Corollary 13.8): a paid map with magic blocks passing the vacuum point literally, whose cable identity with the atom
chart of `Q_R` is `Σ C (B ⊗ I) = (I ⊗ B) h`. -/
theorem exists_carrierRightPassCable :
    ∃ f : Matrix (carrierFine D DR × Fin T.split.blockCount) (Fin T.split.blockCount × carrierFine D DR) ℂ,
      (∃ G s read, Nonempty (((T.maximalCodeCut DR.root G s read).tensor (C.packetAt DL.control tag).val.cut).PaidMap
        ((C.packetAt DL.control tag).val.cut.tensor (T.maximalCodeCut DR.root G s read)) f)) ∧
      CheckerboardBlockProjections f ∧
      successiveCablePassage (C.packetAt DL.control tag).val.right.operator
          (C.packetAt DL.control tag).val.right.operator *
          (T.codeAtomProbeChart DR.root ⊗ₖ (1 : Matrix (carrierFine D DR) (carrierFine D DR) ℂ)) =
        ((1 : Matrix (carrierFine D DR) (carrierFine D DR) ℂ) ⊗ₖ T.codeAtomProbeChart DR.root) * f ∧
      ∀ k, passageBlock f k DR.root = if k = DR.root then 1 else 0 := by
  obtain ⟨G, s, read, f, paid, blocks, cable, point⟩ :=
    (C.packetAt DL.control tag).val.right.exists_maximalCodePaid DR
  exact ⟨f, ⟨G, s, read, paid⟩, blocks, cable, point⟩

/-- **The passage of `Q_L` through the carrier is the restriction of the cable of the physical passage**
(Corollary 13.8). -/
theorem exists_carrierLeftPassCable :
    ∃ f : Matrix (carrierFine D DR × Fin L.split.blockCount) (Fin L.split.blockCount × carrierFine D DR) ℂ,
      (∃ G s read, Nonempty (((L.maximalCodeCut DL.root G s read).tensor (C.packetAt DL.control tag).val.cut).PaidMap
        ((C.packetAt DL.control tag).val.cut.tensor (L.maximalCodeCut DL.root G s read)) f)) ∧
      CheckerboardBlockProjections f ∧
      successiveCablePassage (C.packetAt DL.control tag).val.left.operator
          (C.packetAt DL.control tag).val.left.operator *
          (L.codeAtomProbeChart DL.root ⊗ₖ (1 : Matrix (carrierFine D DR) (carrierFine D DR) ℂ)) =
        ((1 : Matrix (carrierFine D DR) (carrierFine D DR) ℂ) ⊗ₖ L.codeAtomProbeChart DL.root) * f ∧
      ∀ k, passageBlock f k DL.root = if k = DL.root then 1 else 0 := by
  obtain ⟨G, s, read, f, paid, blocks, cable, point⟩ :=
    (C.packetAt DL.control tag).val.left.exists_maximalCodePaid DL
  exact ⟨f, ⟨G, s, read, paid⟩, blocks, cable, point⟩

/-- **The passages of the codes through the carrier**: `Q_R`, `Q_L` by the restricted cables of the
physical passages Corollary 13.8 and `D_R` by the class passage `τ`, the class restriction of the physical passage
of `A_R` (Lemma 14.24). -/
def carrierPass : (c : EntranceCode) →
    Matrix (carrierFine D DR × EntranceCodeType D (L := L) (T := T) DR c)
      (EntranceCodeType D (L := L) (T := T) DR c × carrierFine D DR) ℂ
  | .right => Classical.choose (exists_carrierRightPassCable D DL DR C tag)
  | .left => Classical.choose (exists_carrierLeftPassCable D DL DR C tag)
  | .classCode => rightCarryClassPassage
      (DR.control.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader DL.control tag).chart)
      (C.packetAt DL.control tag).val.right.operator

/-- The carrier passes on the right through a maximal code cut. -/
theorem carrierPass_right :
    (∃ G s read, Nonempty (((T.maximalCodeCut DR.root G s read).tensor (C.packetAt DL.control tag).val.cut).PaidMap
        ((C.packetAt DL.control tag).val.cut.tensor (T.maximalCodeCut DR.root G s read))
          (carrierPass D DL DR C tag .right))) ∧
      CheckerboardBlockProjections (carrierPass D DL DR C tag .right) ∧
      ∀ k, passageBlock (carrierPass D DL DR C tag .right) k DR.root = if k = DR.root then 1 else 0 := by
  obtain ⟨paid, blocks, -, point⟩ := Classical.choose_spec (exists_carrierRightPassCable D DL DR C tag)
  exact ⟨paid, blocks, point⟩

/-- The carrier passes on the left through a maximal code cut. -/
theorem carrierPass_left :
    (∃ G s read, Nonempty (((L.maximalCodeCut DL.root G s read).tensor (C.packetAt DL.control tag).val.cut).PaidMap
        ((C.packetAt DL.control tag).val.cut.tensor (L.maximalCodeCut DL.root G s read))
          (carrierPass D DL DR C tag .left))) ∧
      CheckerboardBlockProjections (carrierPass D DL DR C tag .left) ∧
      ∀ k, passageBlock (carrierPass D DL DR C tag .left) k DL.root = if k = DL.root then 1 else 0 := by
  obtain ⟨paid, blocks, -, point⟩ := Classical.choose_spec (exists_carrierLeftPassCable D DL DR C tag)
  exact ⟨paid, blocks, point⟩

/-- **The cable identity of the passage of `Q_R` through the carrier** (Corollary 13.8). -/
theorem carrierPass_right_cable :
    successiveCablePassage (C.packetAt DL.control tag).val.right.operator
        (C.packetAt DL.control tag).val.right.operator *
        (T.codeAtomProbeChart DR.root ⊗ₖ (1 : Matrix (carrierFine D DR) (carrierFine D DR) ℂ)) =
      ((1 : Matrix (carrierFine D DR) (carrierFine D DR) ℂ) ⊗ₖ T.codeAtomProbeChart DR.root) *
        @id (Matrix (carrierFine D DR × Fin T.split.blockCount) (Fin T.split.blockCount × carrierFine D DR) ℂ)
          (carrierPass D DL DR C tag .right) :=
  (Classical.choose_spec (exists_carrierRightPassCable D DL DR C tag)).2.2.1

/-- **The cable identity of the passage of `Q_L` through the carrier** (Corollary 13.8). -/
theorem carrierPass_left_cable :
    successiveCablePassage (C.packetAt DL.control tag).val.left.operator
        (C.packetAt DL.control tag).val.left.operator *
        (L.codeAtomProbeChart DL.root ⊗ₖ (1 : Matrix (carrierFine D DR) (carrierFine D DR) ℂ)) =
      ((1 : Matrix (carrierFine D DR) (carrierFine D DR) ℂ) ⊗ₖ L.codeAtomProbeChart DL.root) *
        @id (Matrix (carrierFine D DR × Fin L.split.blockCount) (Fin L.split.blockCount × carrierFine D DR) ℂ)
          (carrierPass D DL DR C tag .left) :=
  (Classical.choose_spec (exists_carrierLeftPassCable D DL DR C tag)).2.2.1

/-- **The class passage of the carrier is the class restriction of the physical passage of `A_R`**
(Section 13). -/
theorem carrierPass_classCode_eq :
    carrierPass D DL DR C tag .classCode =
      rightCarryClassPassage (DR.control.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader DL.control tag).chart)
        (C.packetAt DL.control tag).val.right.operator :=
  rfl

/-- The carrier passes through the class code reader. -/
theorem carrierPass_classCode :
    Nonempty (((C.originalNeutralCarryReader DL.control tag).tensor (C.packetAt DL.control tag).val.cut).PaidMap
        ((C.packetAt DL.control tag).val.cut.tensor (C.originalNeutralCarryReader DL.control tag))
          (carrierPass D DL DR C tag .classCode)) ∧
      CheckerboardBlockProjections (carrierPass D DL DR C tag .classCode) ∧
      ∀ j, carrierPass D DL DR C tag .classCode *ᵥ Pi.single (j, j) 1 = Pi.single (j, j) 1 := by
  obtain ⟨-, blocks, matched, paid, -⟩ := C.exists_originalRightNeutralCarryPassage DL.control tag
  exact ⟨⟨paid⟩, blocks, matched⟩

/-- The chart of the class reader cut is the entrance code chart of the class code. -/
theorem classReaderCut_chart_eq :
    (C.originalNeutralCarryReader DL.control tag).chart = entranceCodeChart D DL DR C .classCode :=
  D.originalNeutralCarryReader_chart_classCode DR C DL.control tag

variable (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- The code family `Q_R`, `Q_L`, `D_R` of the placed exchanges `ex`. -/
abbrev carrierCodes : CodeFamily EntranceCode :=
  (entranceExchangeFamily D DL DR C ex opposite fixes probes).codeFamily M edge left right conjK keep
    (fun w => finite _ w)

/-- **The cables of the passages through the carrier restrict to the class reader as the crossings of
the family** (Section 13): `c_t (I ⊗ θ) = (θ ⊗ I) C_{t D_R}` for the three codes. The
anchors are the root of `Q_s` (the point flip of 8(a) against the root column of the crossing of
`D_R` through `Q_s`) and the copied diagonal of `D_R` (the matched blocks of `τ` and `fixesCopy`). -/
theorem carrierClassRestrict
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (t : EntranceCode) :
    mixedProbePassage (carrierPass D DL DR C tag t) (carrierPass D DL DR C tag t) *
        ((1 : Matrix (EntranceCodeType D (L := L) (T := T) DR t) (EntranceCodeType D (L := L) (T := T) DR t) ℂ) ⊗ₖ
          diagonalReaderOf (Equiv.refl (carrierFine D DR))) =
      (diagonalReaderOf (Equiv.refl (carrierFine D DR)) ⊗ₖ
        (1 : Matrix (EntranceCodeType D (L := L) (T := T) DR t) (EntranceCodeType D (L := L) (T := T) DR t) ℂ)) *
        @id (Matrix (carrierFine D DR × EntranceCodeType D (L := L) (T := T) DR t)
            (EntranceCodeType D (L := L) (T := T) DR t × carrierFine D DR) ℂ)
          ((carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).cross t .classCode) := by
  have : Nonempty (Fin T.split.blockCount) := ⟨DR.root⟩
  have : Nonempty (Fin L.split.blockCount) := ⟨DL.root⟩
  have := entranceCodeType_nonempty D DL DR .right
  have := entranceCodeType_nonempty D DL DR .left
  have hDc := classReaderCut_chart_eq D DL DR C tag
  have θiso := diagonalReaderOf_isometry (Equiv.refl (carrierFine D DR))
  have unitD := diagonalReaderOf_unit (Equiv.refl (carrierFine D DR))
  cases t with
  | right =>
    obtain ⟨⟨G, s, read, ⟨paid⟩⟩, blocks, point⟩ := carrierPass_right D DL DR C tag
    let S := (ex .right .classCode).rechart (J' := (T.maximalCodeCut DR.root G s read).chart) rfl hDc.symm
    exact D.cable_restricts_of_anchor DR.control paid blocks (carrierClassReaderIn D DL DR C tag)
      (carrierClassReaderOut D DL DR C tag) θiso unitD finite S (probes .right).some (fun _ => DR.root)
      (fun d => by
        rw [FramedProductData.readerRestriction_point blocks θiso DR.root point d,
          NativeProbeExchange.rechart_exchange]
        exact ((carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).cross_point_of_column
          .classCode .right DR.root (colR .classCode) d).symm)
      (NativeProbeExchange.rechart_exchange _ _ _)
  | left =>
    obtain ⟨⟨G, s, read, ⟨paid⟩⟩, blocks, point⟩ := carrierPass_left D DL DR C tag
    let S := (ex .left .classCode).rechart (J' := (L.maximalCodeCut DL.root G s read).chart) rfl hDc.symm
    exact D.cable_restricts_of_anchor DR.control paid blocks (carrierClassReaderIn D DL DR C tag)
      (carrierClassReaderOut D DL DR C tag) θiso unitD finite S (probes .left).some (fun _ => DL.root)
      (fun d => by
        rw [FramedProductData.readerRestriction_point blocks θiso DL.root point d,
          NativeProbeExchange.rechart_exchange]
        exact ((carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).cross_point_of_column
          .classCode .left DL.root (colL .classCode) d).symm)
      (NativeProbeExchange.rechart_exchange _ _ _)
  | classCode =>
    obtain ⟨⟨paid⟩, blocks, matched⟩ := carrierPass_classCode D DL DR C tag
    let S := (ex .classCode .classCode).rechart hDc.symm hDc.symm
    exact D.cable_restricts_of_anchor DR.control paid blocks (carrierClassReaderIn D DL DR C tag)
      (carrierClassReaderOut D DL DR C tag) θiso unitD finite S (hDc ▸ (probes .classCode).some) id
      (fun d => by
        refine (FramedProductData.readerRestriction_matchedDiagonalOf (Equiv.refl (carrierFine D DR)) blocks
          matched d).trans ?_
        rw [NativeProbeExchange.rechart_exchange]
        exact ((carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).cross_self_diagonal
          .classCode d).symm)
      (NativeProbeExchange.rechart_exchange _ _ _)

/-- **The class reader of a right carrier** (Lemmas 13.19 and 14.24): on a carrier of the
code family whose passages are those of the codes through the carrier `W` of `tag`, the operators
`E_J` are a reader by `D_R`. -/
def carrierClassReader
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (W : (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (carrierFine D DR))
    (pass : ∀ t, W.pass t = carrierPass D DL DR C tag t) :
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Reader W .classCode :=
  CodeFamily.Reader.diagonal W .classCode (Equiv.refl (carrierFine D DR)) fun t => by
    rw [pass t]
    exact carrierClassRestrict D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL t

/-- The projections of the carrier class reader are the matrix units at `(J, J)`. -/
theorem carrierClassReader_proj
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (W : (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (carrierFine D DR))
    (pass : ∀ t, W.pass t = carrierPass D DL DR C tag t) (J : carrierFine D DR) (x y : carrierFine D DR) :
    (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL W pass).proj
      J x y = if x = J ∧ y = J then 1 else 0 := rfl

end SymPlGH.Record.Direct

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker Classical

section ClassMergeOfLength

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {p q : R.PortCurrent}

theorem projector_table_on_pin_of {s : R.PortCurrent}
    (G : NativePacketCut R embed (fun _ : Fin 1 => side) (fun _ => s) C)
    (Q : Matrix I C ℂ) (chart : G.chart = physicalPinChart (singleHostNumbering colour) * Q) (y x : I) :
    embed (G.projector.table (singleHostNumbering colour y) (singleHostNumbering colour x)) =
      embed (G.projectorScale : P.field.K) * (Q * Qᴴ) y x := by
  have read := congrFun (congrFun G.projectorRead (singleHostNumbering colour y)) (singleHostNumbering colour x)
  change embed (G.projector.table (singleHostNumbering colour y) (singleHostNumbering colour x)) =
    embed (G.projectorScale : P.field.K) *
      (G.chart * G.chartᴴ) (singleHostNumbering colour y) (singleHostNumbering colour x) at read
  first | rw [read, chart, Matrix.conjTranspose_mul] | (rw [read, chart]; dsimp only; rw [Matrix.conjTranspose_mul])
  congr 1
  have sandwich (F : Matrix I I ℂ) :
      (physicalPinChart (singleHostNumbering colour) * F * (physicalPinChart (singleHostNumbering colour))ᴴ)
        (singleHostNumbering colour y) (singleHostNumbering colour x) = F y x := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalPinChart, (singleHostNumbering colour).injective.eq_iff,
      ite_mul, mul_ite]
  simpa only [Matrix.mul_assoc] using sandwich (Q * Qᴴ)

set_option maxHeartbeats 1100000 in
/-- **The class merge at any three cut lengths of the right ratio**: the coordinate product of two
class cuts into a third, paid as in `paidClassMerge`, whenever the output-to-input length ratio is the
reciprocal balanced width (for instance on a dual cut). -/
def paidClassMergeOfLength (A : NativePacketCut R embed (fun _ : Fin 1 => side) (fun _ => p) C)
    (B : NativePacketCut R embed (fun _ : Fin 1 => side) (fun _ => q) C)
    (T : NativePacketCut R embed (fun _ : Fin 1 => side) (fun _ => p + q) C)
    (label : I → C) (width : ℕ) (phaseA phaseB : I → ℂ)
    (first : A.chart = physicalPinChart (singleHostNumbering colour) * phasedClassChart label width phaseA)
    (last : B.chart = physicalPinChart (singleHostNumbering colour) * phasedClassChart label width phaseB)
    (product : T.chart = physicalPinChart (singleHostNumbering colour) *
      phasedClassChart label width (fun i => phaseA i * phaseB i))
    (length : ((T.gauge / (A.gauge * B.gauge) : ℂˣ) : ℂ) = (balancedCopyScale width)⁻¹)
    (complete : ∀ x : Fin l ⊕ Fin r, shoreSide x = side → x ∈ Set.range colour) :
    (A.tensor B).PaidMap T (coordinateCopy (C := C))ᴴ where
  placed := A.projector.mergeMarkedOutputs B.projector
  scale := A.projectorScale * B.projectorScale
  read := by
    let G := A.projector.mergeMarkedOutputs B.projector
    let pins := singleHostNumbering colour
    let pair := returnAppendPins pins pins
    let scale := (↑A.projectorScale : P.field.K) * ↑B.projectorScale
    let U := phasedClassChart label width phaseA
    let V := phasedClassChart label width phaseB
    let W := phasedClassChart label width (fun i => phaseA i * phaseB i)
    have sites := singleHostNumbering_complete colour (side := side) complete
    have pairs := returnAppendPins_complete pins pins sites sites
    have raw : (G.table.submatrix pins pair).map embed =
        embed scale • ((coordinateCopy (C := I))ᴴ * ((U * Uᴴ) ⊗ₖ (V * Vᴴ))) := by
      ext y ⟨x,z⟩
      change embed (G.table (pins y) (Fin.append (pins x) (pins z))) = _
      rw [show G = A.projector.mergeMarkedOutputs B.projector from rfl,table_mergeMarkedOutputs,map_mul,
        projector_table_on_pin_of A U first,projector_table_on_pin_of B V last,
        Matrix.smul_apply,smul_eq_mul,coordinateCopy_adjoint_mul_apply,Matrix.kronecker_apply,
        show embed scale = embed (A.projectorScale : P.field.K) * embed (B.projectorScale : P.field.K) from
          map_mul _ _ _]
      ring
    have supported : (G.table.submatrix pins pair).map embed =
        embed scale • (W * ((balancedCopyScale width)⁻¹ • (coordinateCopy (C := C))ᴴ) * (U ⊗ₖ V)ᴴ) := by
      rw [raw,Matrix.mul_kronecker_mul,← Matrix.mul_assoc,coordinateProduct_sameClassCharts,
        Matrix.conjTranspose_kronecker,Matrix.mul_smul]
    have actual := G.table_map_numberedCode pair pins pairs sites embed (U ⊗ₖ V) W
      ((balancedCopyScale width)⁻¹ • (coordinateCopy (C := C))ᴴ) scale supported
    rw [← orderedProductChart_numbered pins pins U V] at actual
    change G.table.map embed = (embed scale * (↑(T.gauge / (A.gauge * B.gauge)) : ℂ)) •
      (T.chart * (coordinateCopy (C := C))ᴴ * (orderedProductChart A.chart B.chart)ᴴ)
    rw [actual,length,first,last,product,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

end ClassMergeOfLength

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}

/-- The dual of a one-site class cut is the class cut of the conjugate phases. -/
theorem dual_chart_of_class {cur : Fin 1 → R.PortCurrent}
    (A : NativePacketCut R embed (fun _ : Fin 1 => side) cur C) (label : I → C) (width : ℕ) (phase : I → ℂ)
    (chart : A.chart = physicalPinChart (singleHostNumbering colour) * phasedClassChart label width phase) :
    A.dual.chart = physicalPinChart (singleHostNumbering colour) *
      phasedClassChart label width (fun i => star (phase i)) := by
  ext w c
  change star (A.chart (w ∘ Fin.rev) c) = _
  have fixed : w ∘ Fin.rev = w := funext fun i => congrArg w (Subsingleton.elim _ _)
  rw [fixed, chart]
  simp only [Matrix.mul_apply, star_sum, star_mul', physicalPinChart, phasedClassChart, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hw : w = singleHostNumbering colour i <;> by_cases hc : label i = c <;>
    simp [hw, hc, balancedCopyScale_star, star_inv₀]

end SymPlGH.TwoSorted.NativePacketCut

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix

variable {X U : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]

/-- The vacuum row of a magic passage whose vacuum column is the point flip. -/
theorem passage_root_row {f : Matrix (X × U) (U × X) ℂ} (blocks : CheckerboardBlockProjections f) (root : U)
    (point : ∀ k, passageBlock f k root = if k = root then 1 else 0) (j : U) :
    passageBlock f root j = if j = root then 1 else 0 := by
  by_cases e : j = root
  · subst e
    rw [point]
  · have h := blocks.rowProduct root j root
    simp only [point root, ↓reduceIte, Matrix.mul_one, e] at h
    simpa [e] using h

/-- **The point flip of the opposite passage.** -/
theorem oppositeProbePassage_point {f : Matrix (X × U) (U × X) ℂ} (blocks : CheckerboardBlockProjections f)
    (root : U) (point : ∀ k, passageBlock f k root = if k = root then 1 else 0) (k : U) :
    passageBlock (oppositeProbePassage f) k root = if k = root then 1 else 0 := by
  rw [SymPlGH.Record.Direct.passageBlock_oppositeProbePassage, passage_root_row blocks root point k]
  by_cases e : k = root <;> simp [e]

/-- **The matched diagonal of the opposite class passage.** -/
theorem oppositeProbePassage_matched {τ : Matrix (X × X) (X × X) ℂ} (blocks : CheckerboardBlockProjections τ)
    (matched : ∀ j, τ *ᵥ (Pi.single (j, j) 1 : X × X → ℂ) = Pi.single (j, j) 1) (j : X) :
    oppositeProbePassage τ *ᵥ (Pi.single (j, j) 1 : X × X → ℂ) = Pi.single (j, j) 1 := by
  funext ⟨x, m⟩
  have row := matched_row (Equiv.refl X) blocks matched j m x
  simp only [Equiv.refl_apply] at row
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp only [and_self, ite_true]
  change passageBlock (oppositeProbePassage τ) m j x j = _
  rw [SymPlGH.Record.Direct.passageBlock_oppositeProbePassage, Matrix.transpose_apply, row]
  by_cases hx : x = j <;> by_cases hm : m = j <;> simp [hx, hm]

end SymPlGH.CopyPartition

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod) (tag : RightCarryLabel period phasePeriod)

/-- The chart of the dual cut of the carrier packet, written as a pin chart times a phased class
chart. -/
theorem carrierDualCut_chart :
    (C.packetAt DL.control tag).val.cut.dual.chart =
      physicalPinChart (singleHostNumbering (rightCarryColour q q)) *
        phasedClassChart (fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))
          C.fine.width (fun i => star (carrierPhase D DR tag i)) :=
  NativePacketCut.dual_chart_of_class _ _ _ _ (carrierCut_chart D DL DR C tag)

/-- The dual carrier current is the same current with zero added. -/
theorem carrierDualCurrent_zero_add :
    (fun j : Fin 1 => -((fun _ : Fin 1 => -((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent)) j.rev)) =
      (fun _ : Fin 1 => 0 + -(-((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent))) := by
  funext _
  rw [zero_add]

/-- **The reader of the mate carrier, placed**: the curry of the coordinate product of `D_R` with the
dual carrier `W^v` through its own duality. -/
def carrierDualClassReaderIn :
    (C.originalNeutralCarryReader DL.control tag).PaidMap
      ((C.packetAt DL.control tag).val.cut.dual.tensor (C.packetAt DL.control tag).val.cut.dual.dual)
      (diagonalReaderOf (Equiv.refl (carrierFine D DR))) :=
  bentCopy_eq_diagonalReader D DR ▸ NativePacketCut.PaidMap.ofRetypedTensorLeft
    (NativePacketCut.PaidMap.backInputBend
      (NativePacketCut.paidClassMergeOfLength (colour := rightCarryColour q q)
        (C.originalNeutralCarryReader DL.control tag) (C.packetAt DL.control tag).val.cut.dual
        ((C.packetAt DL.control tag).val.cut.dual.retypeCurrents (carrierDualCurrent_zero_add D tag))
        (fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) C.fine.width
        (fun _ => 1) (fun i => star (carrierPhase D DR tag i))
        (classReaderCut_chart D DL DR C tag) (carrierDualCut_chart D DL DR C tag)
        (by
          rw [NativePacketCut.retypeCurrents_chart, carrierDualCut_chart]
          simp only [one_mul])
        (by
          have ratio : (C.packetAt DL.control tag).val.cut.dual.gauge /
              ((C.originalNeutralCarryReader DL.control tag).gauge * (C.packetAt DL.control tag).val.cut.dual.gauge) =
              (C.originalNeutralCarryReader DL.control tag).gauge⁻¹ := by
            rw [div_eq_mul_inv, _root_.mul_inv_rev, mul_inv_cancel_left]
          rw [NativePacketCut.retypeCurrents_gauge, ratio, Units.val_inv_eq_inv_val, classReaderCut_gauge])
        (rightCarryColour_complete q q)))

/-- The squared gauge ratio of the mate reader. -/
def carrierDualClassReaderGauge : D.presentation.field.Kˣ :=
  ((((C.packetAt DL.control tag).val.cut.squaredGaugeOfBalanced C.fine.width C.fine.width_pos
      (carrierCut_gauge D DL DR C tag)).dual.tensor
    ((C.packetAt DL.control tag).val.cut.squaredGaugeOfBalanced C.fine.width C.fine.width_pos
      (carrierCut_gauge D DL DR C tag)).dual.dual).factor /
    ((C.originalNeutralCarryReader DL.control tag).squaredGaugeOfBalanced C.fine.width C.fine.width_pos
      (classReaderCut_gauge D DL DR C tag)).factor)

/-- The adjoint mate reader, placed. -/
def carrierDualClassReaderOut :
    ((C.packetAt DL.control tag).val.cut.dual.tensor (C.packetAt DL.control tag).val.cut.dual.dual).PaidMap
      (C.originalNeutralCarryReader DL.control tag) (diagonalReaderOf (Equiv.refl (carrierFine D DR)))ᴴ :=
  (carrierDualClassReaderIn D DL DR C tag).adjointOfGauge DR.control.mirror DR.control.conjugate
    DR.control.compatible DR.control.edge DR.control.left DR.control.right
    (carrierDualClassReaderGauge D DL DR C tag)
    (NativePacketCut.SquaredGauge.ratio_read _ _)

variable (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- **The cables of the mate passages restrict to the class reader as the crossings of the family**
(Lemmas 14.13 and 14.24 for `W^v`): the mate passages are the opposite passages, paid through the
dual carrier cut (`genuineProbeMate`). -/
theorem carrierDualClassRestrict
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (t : EntranceCode) :
    mixedProbePassage (oppositeProbePassage (carrierPass D DL DR C tag t))
        (oppositeProbePassage (carrierPass D DL DR C tag t)) *
        ((1 : Matrix (EntranceCodeType D (L := L) (T := T) DR t) (EntranceCodeType D (L := L) (T := T) DR t) ℂ) ⊗ₖ
          diagonalReaderOf (Equiv.refl (carrierFine D DR))) =
      (diagonalReaderOf (Equiv.refl (carrierFine D DR)) ⊗ₖ
        (1 : Matrix (EntranceCodeType D (L := L) (T := T) DR t) (EntranceCodeType D (L := L) (T := T) DR t) ℂ)) *
        @id (Matrix (carrierFine D DR × EntranceCodeType D (L := L) (T := T) DR t)
            (EntranceCodeType D (L := L) (T := T) DR t × carrierFine D DR) ℂ)
          ((carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).cross t .classCode) := by
  have : Nonempty (Fin T.split.blockCount) := ⟨DR.root⟩
  have : Nonempty (Fin L.split.blockCount) := ⟨DL.root⟩
  have := entranceCodeType_nonempty D DL DR .right
  have := entranceCodeType_nonempty D DL DR .left
  have hDc := classReaderCut_chart_eq D DL DR C tag
  have θiso := diagonalReaderOf_isometry (Equiv.refl (carrierFine D DR))
  have unitD := diagonalReaderOf_unit (Equiv.refl (carrierFine D DR))
  cases t with
  | right =>
    obtain ⟨⟨G, s, read, ⟨paid⟩⟩, blocks, point⟩ := carrierPass_right D DL DR C tag
    let S := (ex .right .classCode).rechart (J' := (T.maximalCodeCut DR.root G s read).chart) rfl hDc.symm
    exact D.cable_restricts_of_anchor DR.control (paid.genuineProbeMate DR.control blocks.hermitian)
      (CheckerboardBlockProjections.opposite blocks) (carrierDualClassReaderIn D DL DR C tag)
      (carrierDualClassReaderOut D DL DR C tag) θiso unitD finite S (probes .right).some (fun _ => DR.root)
      (fun d => by
        rw [FramedProductData.readerRestriction_point (CheckerboardBlockProjections.opposite blocks) θiso DR.root
          (oppositeProbePassage_point blocks DR.root point) d, NativeProbeExchange.rechart_exchange]
        exact ((carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).cross_point_of_column
          .classCode .right DR.root (colR .classCode) d).symm)
      (NativeProbeExchange.rechart_exchange _ _ _)
  | left =>
    obtain ⟨⟨G, s, read, ⟨paid⟩⟩, blocks, point⟩ := carrierPass_left D DL DR C tag
    let S := (ex .left .classCode).rechart (J' := (L.maximalCodeCut DL.root G s read).chart) rfl hDc.symm
    exact D.cable_restricts_of_anchor DR.control (paid.genuineProbeMate DR.control blocks.hermitian)
      (CheckerboardBlockProjections.opposite blocks) (carrierDualClassReaderIn D DL DR C tag)
      (carrierDualClassReaderOut D DL DR C tag) θiso unitD finite S (probes .left).some (fun _ => DL.root)
      (fun d => by
        rw [FramedProductData.readerRestriction_point (CheckerboardBlockProjections.opposite blocks) θiso DL.root
          (oppositeProbePassage_point blocks DL.root point) d, NativeProbeExchange.rechart_exchange]
        exact ((carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).cross_point_of_column
          .classCode .left DL.root (colL .classCode) d).symm)
      (NativeProbeExchange.rechart_exchange _ _ _)
  | classCode =>
    obtain ⟨⟨paid⟩, blocks, matched⟩ := carrierPass_classCode D DL DR C tag
    let S := (ex .classCode .classCode).rechart hDc.symm hDc.symm
    exact D.cable_restricts_of_anchor DR.control (paid.genuineProbeMate DR.control blocks.hermitian)
      (CheckerboardBlockProjections.opposite blocks) (carrierDualClassReaderIn D DL DR C tag)
      (carrierDualClassReaderOut D DL DR C tag) θiso unitD finite S (hDc ▸ (probes .classCode).some) id
      (fun d => by
        refine (FramedProductData.readerRestriction_matchedDiagonalOf (Equiv.refl (carrierFine D DR))
          (CheckerboardBlockProjections.opposite blocks) (oppositeProbePassage_matched blocks matched) d).trans ?_
        rw [NativeProbeExchange.rechart_exchange]
        exact ((carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).cross_self_diagonal
          .classCode d).symm)
      (NativeProbeExchange.rechart_exchange _ _ _)

/-- **The class reader of the mate carrier** `W^v` (Lemma 14.13): on a carrier of the family whose
passages are the mates (the opposite passages, `MateCarriers`) of those through `W`, the operators `E_J`
are a reader by `D_R`. -/
def carrierDualClassReader
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (W : (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (carrierFine D DR))
    (pass : ∀ t, W.pass t = oppositeProbePassage (carrierPass D DL DR C tag t)) :
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Reader W .classCode :=
  CodeFamily.Reader.diagonal W .classCode (Equiv.refl (carrierFine D DR)) fun t => by
    rw [pass t]
    exact carrierDualClassRestrict D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL t

/-- **The class reader of the mate carrier `W.mate`** (for Lemma 14.32). -/
def carrierMateClassReader
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (W : (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (carrierFine D DR))
    (pass : ∀ t, W.pass t = carrierPass D DL DR C tag t) :
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Reader
      (CodeFamily.Carrier.mate W) .classCode :=
  carrierDualClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL
    (CodeFamily.Carrier.mate W) fun t => by
      change oppositeProbePassage (W.pass t) = _
      rw [pass t]

end SymPlGH.Record.Direct
