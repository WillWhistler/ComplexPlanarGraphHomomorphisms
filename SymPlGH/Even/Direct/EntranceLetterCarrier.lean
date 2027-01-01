module

public import SymPlGH.Even.Direct.EntrancePointedExchanges
public import SymPlGH.Even.Direct.RailCarrier
public import SymPlGH.Even.Direct.CodeLetterPaid
public import SymPlGH.Even.Direct.CarrierCodeHalfBraid
public import SymPlGH.Core.ProbeHalfBraidReversed
public import SymPlGH.Even.Direct.CarrierMaximalCodePassage
public import SymPlGH.Even.Direct.CarrierCodePassage

/-!
# A letter passed by the three codes is a carrier of the even code family

See Section 14.
Let a letter cut be passed by the three codes `Q_R`, `Q_L`, `D_R` (`CodeLetterRead`), the passages of the maximal
codes fixing their roots (the point flips of 8(a)). With the exchanges of the family at their roots
(`exists_anchoredEntranceExchanges`) and code cuts on the code charts (from probe placements through one strand),
the passages are a carrier of the code family: the self pairs are half-braids by 8(c)
(`probeHalfBraid_selfExchange_of_letter`), the pairs whose first code is maximal by 8(d) through the root of that
code (`probeHalfBraid_pointedExchange_of_letter`), and the pairs `(D_R, Q_s)` are the reversed pairs
(`ProbeHalfBraid.reversed`, the exchange `D_R → Q_s` being the adjoint of `Q_s → D_R`). This applies to the carriers
`W` Corollary 13.8 and, by `CodeFamily.Carrier.mate`, to their duals.

* `NativeProbePlacement.identityCut`: the code cut on the chart of a probe placement, gauge one.
* `entranceLetterCarrier`: the carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix

/-- The code cut on the chart of a probe placement: its placed identity is the range projection; gauge one. -/
def NativeProbePlacement.identityCut {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {emb : P.field.K →+* ℂ} {I Dc : Type} [Fintype I] [DecidableEq I] [Fintype Dc] [DecidableEq Dc] {side : Bool}
    {colour : I ↪ Fin l ⊕ Fin r} {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) Dc ℂ}
    (U : NativeProbePlacement R colour emb side probe J) : NativePacketCut R emb probe 0 Dc where
  chart := J
  isometry := U.chartIso
  gauge := 1
  projector := U.identity
  projectorScale := Units.mk0 _ U.identityLive
  projectorRead := U.identityRead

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

/-- The code family of the entrance exchanges. -/
abbrev entranceCodes : CodeFamily EntranceCode :=
  exchangeCodes D (entranceExchangeFamily D DL DR C ex opposite fixes probes) M edge left right conjK keep finite

/-- **A letter passed by the three codes is a carrier of the code family** (Section 13):
given the anchors of the roots of `Q_R`, `Q_L` in their exchanges, probe placements of the three codes through
the strand `A_R`, and the passages of the codes through the letter, those of the maximal codes fixing their roots. -/
def entranceLetterCarrier
    (anchorR : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .right t).exchange *ᵥ
          (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1)
    (anchorL : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .left t).exchange *ᵥ
          (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1)
    (U : ∀ c, NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c))
    {n : ℕ} {w : Fin n → Bool} {t : Fin n → D.residuePalette.PortCurrent} {Y : Type} [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (Lc : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding w t Y)
    (W : ∀ c, CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding w t Lc.chart
      (entranceCodeWord c) 0 (entranceCodeChart D DL DR C c))
    (pointR : ∀ k : Fin T.split.blockCount, passageBlock (W .right).operator k DR.root = if k = DR.root then 1 else 0)
    (pointL : ∀ k : Fin L.split.blockCount, passageBlock (W .left).operator k DL.root = if k = DL.root then 1 else 0) :
    (entranceCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier Y where
  pass c := (W c).operator
  unitary c := (W c).blocks.unitary
  magic c := (W c).blocks
  braid s u := by
    have := entranceCodeType_nonempty D DL DR .right
    have := entranceCodeType_nonempty D DL DR .left
    have := entranceCodeType_nonempty D DL DR .classCode
    let paid := fun c => (W c).toPaid Lc (NativeProbePlacement.identityCut (U c)) rfl rfl
    have fixed : ∀ c, (ex c c).exchange * coordinateCopy (C := EntranceCodeType D (L := L) (T := T) DR c) =
        coordinateCopy := fun c => by rw [coordinateCopy_eq_copyMatrix_of]; exact fixes c
    have self : ∀ c, ProbeHalfBraid (ex c c).exchange (W c).operator (W c).operator := by
      intro c
      cases c
      · exact D.probeHalfBraid_selfExchange_of_letter DR.control (paid .right) (W .right).blocks (ex .right .right)
          (fixed .right) (U .right) rfl finite
      · exact D.probeHalfBraid_selfExchange_of_letter DR.control (paid .left) (W .left).blocks (ex .left .left)
          (fixed .left) (U .left) rfl finite
      · exact D.probeHalfBraid_selfExchange_of_letter DR.control (paid .classCode) (W .classCode).blocks
          (ex .classCode .classCode) (fixed .classCode) (U .classCode) rfl finite
    have fromR : ∀ c, ProbeHalfBraid (ex .right c).exchange (W .right).operator (W c).operator := by
      intro c
      cases c
      · exact self .right
      · exact D.probeHalfBraid_pointedExchange_of_letter DR.control (paid .right) (paid .left) (W .right).blocks
          (W .left).blocks (ex .right .left) DR.root pointR (anchorR .left) (U .right) rfl (U .left) rfl finite
      · exact D.probeHalfBraid_pointedExchange_of_letter DR.control (paid .right) (paid .classCode)
          (W .right).blocks (W .classCode).blocks (ex .right .classCode) DR.root pointR (anchorR .classCode)
          (U .right) rfl (U .classCode) rfl finite
    have fromL : ∀ c, ProbeHalfBraid (ex .left c).exchange (W .left).operator (W c).operator := by
      intro c
      cases c
      · exact D.probeHalfBraid_pointedExchange_of_letter DR.control (paid .left) (paid .right) (W .left).blocks
          (W .right).blocks (ex .left .right) DL.root pointL (anchorL .right) (U .left) rfl (U .right) rfl finite
      · exact self .left
      · exact D.probeHalfBraid_pointedExchange_of_letter DR.control (paid .left) (paid .classCode)
          (W .left).blocks (W .classCode).blocks (ex .left .classCode) DL.root pointL (anchorL .classCode)
          (U .left) rfl (U .classCode) rfl finite
    have reversed : ∀ c, ProbeHalfBraid (ex .classCode c).exchange (W .classCode).operator (W c).operator := by
      intro c
      cases c
      · rw [opposite]
        exact (fromR .classCode).reversed (ex .right .classCode).iso (ex .right .classCode).coiso
      · rw [opposite]
        exact (fromL .classCode).reversed (ex .left .classCode).iso (ex .left .classCode).coiso
      · exact self .classCode
    change ProbeHalfBraid (ex s u).exchange (W s).operator (W u).operator
    cases s
    · exact fromR u
    · exact fromL u
    · exact reversed u

/-- **A half-braid survives a change of letter coordinates** (Theorem 14.1): conjugating every block of both passages
by the same unitary keeps the half-braid; this moves a carrier from the chart of its packet to the letter
coordinates of the table (`CodeLetterRead.rechart`). -/
theorem ProbeHalfBraid.transport {X Y A B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {Cx : Matrix (B × A) (A × B) ℂ}
    {Rp : Matrix (X × A) (A × X) ℂ} {Sp : Matrix (X × B) (B × X) ℂ} (h : ProbeHalfBraid Cx Rp Sp)
    (U : Matrix Y X ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) :
    ProbeHalfBraid Cx (transportCodePassage U Rp) (transportCodePassage U Sp) := by
  refine h.restrict Uᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact coiso) (fun a c => ?_) (fun a c => ?_)
  · rw [transportCodePassage_block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  · rw [transportCodePassage_block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul]

end SymPlGH.Record.Direct
