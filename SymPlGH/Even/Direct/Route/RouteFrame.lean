module

public import SymPlGH.Even.Direct.EntranceExchanges
public import SymPlGH.Even.Direct.BankCarrier
public import SymPlGH.Even.Direct.VariantFamily
public import SymPlGH.Evaluation.Frames.SlotResolutionAlgebraic
public import SymPlGH.Core.AlgebraicMatrixEntries
public import SymPlGH.Structure.Sheet.Extension

/-!
# The frame of the even record datum of the route

Lemma 14.24 (the code family `D_R, Q_L, Q_R` and its regular frame), Section 13, and the proof of Theorem 14.1 (the
crossings and the coordinates of the regular range are algebraic).

The codes of the route are the three codes of the entrance with their placed exchanges
(`entranceExchangeFamily`). Their crossings are algebraic (`entranceCross_algebraic`): each exchange is read off its
placement, whose table lies in the field of the datum, between the ordered products of the isometric charts of its
two codes, and the charts are algebraic (`entranceCodeChart_algebraic`). A frame with as many slots of every sort as
the code of that sort has points (`fullSort`, `fullSort_full`) then carries a slot resolution with algebraic
coordinates (`exists_routeFrame`, Lemma 13.27); the three codes have at least two points (`entranceCodes_card_pt`).

The code family of the datum is the local family of Lemma 14.24: one copy of the class code for each variant and the
two
pointed codes, with the entrance exchanges pulled back (`variantFamily`). Its crossings are those of the entrance
(`localCross_algebraic`), and it has at least two points (`localCodes_card_pt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix Kronecker

/-! ## The full frame of a code family -/

section Full

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The full frame of a code family** (Lemma 13.27, the full frame having `n_s` slots of each sort): the points of
the fused code numbered, each slot of the sort of its point; every sort has as many slots as its code has points. -/
def fullSort (h : 2 ≤ Fintype.card F.Pt) : Fin (Fintype.card F.Pt - 2 + 2) → σ :=
  fun i => ((Fintype.equivFin F.Pt).symm (Fin.cast (by omega) i)).1

/-- The full sort has one slot per point of every fibre. -/
theorem fullSort_full (h : 2 ≤ Fintype.card F.Pt) (s : σ) :
    F.slotCount (fullSort F h) s = Fintype.card (F.X s) := by
  classical
  let g : Fin (Fintype.card F.Pt - 2 + 2) ≃ F.Pt := (finCongr (by omega)).trans (Fintype.equivFin F.Pt).symm
  have hg : ∀ i, fullSort F h i = (g i).1 := fun _ => rfl
  show (Finset.univ.filter fun i => fullSort F h i = s).card = _
  rw [← Fintype.card_subtype]
  simp only [hg]
  exact Fintype.card_congr ((Equiv.subtypeEquiv g fun _ => Iff.rfl).trans (Equiv.sigmaSubtype s))

/-- **The frame of a code family with algebraic crossings** (for Lemma 14.32): the full frame carries a slot
resolution with algebraic coordinates. -/
theorem exists_routeFrame (h : 2 ≤ Fintype.card F.Pt) (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y)) :
    ∃ (k : ℕ) (R : F.SlotResolution (fullSort F h) k), ∀ x i, IsAlgebraic ℚ (R.ι x i) :=
  F.slotResolution_exists_algebraic (fullSort F h) (fullSort_full F h) alg

end Full

/-! ## The codes of the entrance -/

section Entrance

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin q ⊕ Fin q}
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side
    (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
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

omit [Nonempty (Fin q)] in
/-- The charts of the entrance codes have algebraic entries. -/
theorem entranceCodeChart_algebraic' (c : EntranceCode) :
    ∀ y z, IsAlgebraic ℚ (entranceCodeChart D DL DR C c y z) :=
  fun y z => entranceCodeChart_algebraic D DL DR C c y z

omit [Nonempty (Fin q)] in
/-- **A placed exchange of two codes with algebraic charts is algebraic**: it is read off its placement, whose table
lies in the field of the datum, between the ordered products of the isometric charts. -/
theorem exchange_algebraic {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {J : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ}
    (G : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding u v J K)
    (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (algJ : ∀ y z, IsAlgebraic ℚ (J y z)) (algK : ∀ y z, IsAlgebraic ℚ (K y z)) :
    ∀ x y, IsAlgebraic ℚ (G.exchange x y) := by
  set c := D.presentation.field.complexEmbedding G.scale
  have hc : c ≠ 0 := (map_ne_zero _).mpr G.scaleLive
  have e : G.exchange = c⁻¹ • ((orderedProductChart K J)ᴴ *
      G.placement.table.map D.presentation.field.complexEmbedding * orderedProductChart J K) := by
    rw [G.read, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, orderedProductChart_isometry K J hK hJ, Matrix.one_mul, Matrix.mul_assoc,
      orderedProductChart_isometry J K hJ hK, Matrix.mul_one]
  have algKJ : ∀ y z, IsAlgebraic ℚ (orderedProductChart K J y z) :=
    AlgEntries.submatrix (AlgEntries.kronecker algK algJ) _ _
  have algJK : ∀ y z, IsAlgebraic ℚ (orderedProductChart J K y z) :=
    AlgEntries.submatrix (AlgEntries.kronecker algJ algK) _ _
  have algT : ∀ y z, IsAlgebraic ℚ (G.placement.table.map D.presentation.field.complexEmbedding y z) :=
    fun y z => D.presentation.field.isAlgebraic_complexEmbedding _
  intro x y
  rw [e, Matrix.smul_apply, smul_eq_mul]
  exact (D.presentation.field.isAlgebraic_complexEmbedding G.scale).inv.mul
    (AlgEntries.mul (AlgEntries.mul (AlgEntries.conjTranspose algKJ) algT) algJK x y)

/-- **The crossings of the codes of the entrance are algebraic** (for Lemma 14.32). -/
theorem entranceCross_algebraic :
    ∀ s t x y, IsAlgebraic ℚ ((exchangeCodes D (entranceExchangeFamily D DL DR C ex opposite fixes probes) M edge
      left right conjK keep finite).cross s t x y) :=
  fun s t => exchange_algebraic D (ex s t) (entranceCodeChart_isometry D DL DR C s)
    (entranceCodeChart_isometry D DL DR C t) (entranceCodeChart_algebraic' D DL DR C s)
    (entranceCodeChart_algebraic' D DL DR C t)

end Entrance

/-! ## The local family -/

section Local

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  {V : Type} [Fintype V] [DecidableEq V]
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

/-- **The crossings of the local family are algebraic** (for Lemma 14.32): they are the crossings of
the entrance codes. -/
theorem localCross_algebraic :
    ∀ s t x y, IsAlgebraic ℚ ((exchangeCodes D (variantFamily D DL DR C ex opposite fixes probes (V := V)) M edge
      left right conjK keep finite).cross s t x y) :=
  fun s t => entranceCross_algebraic D DL DR C ex opposite fixes probes M edge left right conjK keep finite
    (LocalCode.forget s) (LocalCode.forget t)

/-- **The local family has at least two points**: the two pointed codes are nonempty. -/
theorem localCodes_card_pt :
    2 ≤ Fintype.card (exchangeCodes D (variantFamily D DL DR C ex opposite fixes probes (V := V)) M edge left right
      conjK keep finite).Pt := by
  rw [Fintype.card_sigma, Fintype.sum_sum_type]
  have hL : 1 ≤ Fintype.card (EntranceCodeType D (L := L) (T := T) DR .left) :=
    Fintype.card_pos_iff.mpr (entranceCodeType_nonempty D DL DR .left)
  have hR : 1 ≤ Fintype.card (EntranceCodeType D (L := L) (T := T) DR .right) :=
    Fintype.card_pos_iff.mpr (entranceCodeType_nonempty D DL DR .right)
  change 2 ≤ _ + ∑ b : Bool, Fintype.card (EntranceCodeType D (L := L) (T := T) DR (LocalCode.forget (.inr b)))
  rw [Fintype.sum_bool]
  change 2 ≤ _ + (Fintype.card (EntranceCodeType D (L := L) (T := T) DR .right) +
    Fintype.card (EntranceCodeType D (L := L) (T := T) DR .left))
  omega

end Local

end SymPlGH.Record.Direct
