module

public import SymPlGH.Even.Direct.CupLawDiagonal
public import SymPlGH.Even.Direct.BankDualLines
public import SymPlGH.Even.Direct.EntranceWCarrier
public import SymPlGH.Even.Direct.CarrierWLineFacts

/-!
# The names of the even datum: carriers, readers and lines

See Section 14.

For each kind of name of the even datum, the two orientations with their readers (`NameCarriers`), moved
to the letter coordinates `Fin n` by a unitary `U` from the coordinates of the actual carrier:

* `bankNameCarriers`: a current or a pad of a bank, `bankCarrier` read by the left action of the atoms
  (`bankAtomReader`), its mate by the mate of the carried reader (`bankDualReader`), both lines;
* `railNameCarriers`: a physical rail, `railCarrier` read by its point reader and its mate by the
  constant reader at the same point; no lines;
* `carrierNameCarriers`: the carrier `W` of a tag, `entranceCarrierW` read by the class reader, and its
  mate `Wᵛ` by the mate class reader, both lines.

In each case the readers of the two orientations satisfy the cup law (`CupLawRaw`, Lemma 13.23):
`bankName_cupLaws`, `Carrier.pointConst_cupLaws`, `carrierName_cupLaws`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

section Bank

variable {l r : ℕ} {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] (E : ExchangeFamily D.residuePalette σ)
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
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (Bk : NativeBankShoreData C)
  (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s) (E.chart s))

/-- **The cup laws of a current or a pad** (Lemmas 13.23, 14.23 and 14.32): the left atom reader `E_(e a)`
and the dual reader `E_(ψ⁻¹ a)` are matched by the own passage, which moves the point by `ψ σ⁻¹ ψ⁻¹`
(`bankCarrier_pass_matched`). -/
theorem bankName_cupLaws (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) :
    CupLawRaw (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj
        (passageBlock ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass s))
        (bankDualReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj ∧
      CupLawRaw (bankDualReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj
        (passageBlock ((CodeFamily.Carrier.mate (bankCarrier D E M edge left right conjK keep finite Bk U x)).pass s))
        (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj :=
  cupLaw_matched _ ((bankCarrier D E M edge left right conjK keep finite Bk U x).magic s) (bankAtomEquiv Bk x ψ)
    ψ.symm fun a => by
      refine (bankCarrier_pass_matched D E M edge left right conjK keep finite Bk U x s ψ r vacuum a).trans ?_
      rfl

/-- **A current or a pad of a bank as a name** (for Lemma 14.32): the current `x` read by the
left action of the atoms of its own code `s`, its dual by the mate of the carried reader (the transposed
right action), both lines, moved to the letter coordinates by the unitary `V`. -/
def bankNameCarriers {n : ℕ} (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r)
    (V : Matrix (Fin n) (Fin C.split.blockCount) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    NameCarriers (exchangeCodes D E M edge left right conjK keep finite) n :=
  NameCarriers.ofCarrier (bankCarrier D E M edge left right conjK keep finite Bk U x) V iso coiso s
    (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips)
    (bankDualReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips)
    True True
    (fun _ => bankAtomReader_readerLineFacts D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips)
    (fun _ => bankDualReader_readerLineFacts D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips)
    (bankName_cupLaws D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).1
    (bankName_cupLaws D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).2

end Bank

section Rail

variable {l r : ℕ} {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] (E : ExchangeFamily D.residuePalette σ)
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
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s) (E.chart s))

/-- **A physical rail as a name** (for Lemma 14.32): the strand read by its point reader at a
point `p` of a code `s` passed by every exchange, its mate by the constant reader at `p`; no lines. The
two readers satisfy the cup laws (`Carrier.pointConst_cupLaws`). -/
def railNameCarriers {n : ℕ} (s : σ) (p : E.X s)
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s p)
    (V : Matrix (Fin n) I ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    NameCarriers (exchangeCodes D E M edge left right conjK keep finite) n :=
  NameCarriers.ofCarrier (railCarrier D E M edge left right conjK keep finite control U) V iso coiso s
    (railReader D E M edge left right conjK keep finite control U s p flips)
    ((CodeFamily.Carrier.mate (railCarrier D E M edge left right conjK keep finite control U)).constReader
      s p flips)
    False False (fun h => h.elim) (fun h => h.elim)
    ((railCarrier D E M edge left right conjK keep finite control U).pointConst_cupLaws s p flips).1
    ((railCarrier D E M edge left right conjK keep finite control U).pointConst_cupLaws s p flips).2

end Rail

section Carrier

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod) (tag : RightCarryLabel period phasePeriod)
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

/-- **The cup laws of the carrier `W` of a tag** (for Lemma 14.32): the class reader and the
mate class reader are the same diagonal units, matched by the class passage, which fixes the copied
diagonal (`carrierPass_classCode`). -/
theorem carrierName_cupLaws
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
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
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)) :
    CupLawRaw
        (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
          (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR
            anchorL U)).proj
        (passageBlock ((entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
          anchorR anchorL U).pass .classCode))
        (carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
          (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR
            anchorL U)).proj ∧
      CupLawRaw
        (carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
          (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR
            anchorL U)).proj
        (passageBlock ((CodeFamily.Carrier.mate (entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left
          right conjK keep finite anchorR anchorL U)).pass .classCode))
        (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
          (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR
            anchorL U)).proj := by
  have hp := entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
    anchorR anchorL U .classCode
  have m := (carrierPass_classCode D DL DR C tag).2.2
  exact cupLaw_matched _ ((entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep
    finite anchorR anchorL U).magic .classCode) (Equiv.refl _) (Equiv.refl _) fun a => by
      rw [hp]
      exact m a

/-- **The carrier `W` of a tag as a name** (for Lemma 14.32): `W` read by the class reader of
`D_R`, its mate `Wᵛ` by the mate class reader, both lines. -/
def carrierNameCarriers {n : ℕ}
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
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
    (V : Matrix (Fin n) (carrierFine D DR) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    NameCarriers (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) n :=
  NameCarriers.ofCarrier
    (entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U)
    V iso coiso .classCode
    (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
      (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U))
    (carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
      (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U))
    True True
    (fun _ => carrierClassReader_readerLineFacts D DL DR C tag ex opposite fixes probes M edge left right conjK keep
      finite colR colL _ _)
    (fun _ => carrierMateClassReader_readerLineFacts D DL DR C tag ex opposite fixes probes M edge left right conjK
      keep finite colR colL _ _)
    (carrierName_cupLaws D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL
      anchorR anchorL U).1
    (carrierName_cupLaws D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL
      anchorR anchorL U).2

end Carrier

end SymPlGH.Record.Direct
