module

public import SymPlGH.Even.Direct.CarryVariantTransport
public import SymPlGH.Even.Direct.VariantFamily
public import SymPlGH.Even.Direct.Even.EvenRouteReaders
public import SymPlGH.Even.Direct.Even.EvenRouteCoactionCarrier
public import SymPlGH.Problem.Native.NativeProbeFromExchange

/-!
# The carriers of the local family

See Lemma 14.24: one copy `D_v` of `D` is made for each label, with the passages `c_(v,A) = v`,
`c_(v,B) = g⁻¹` (the code on the input left); on the underlying carrier the matrix is always `τ^(a)`; the code
cable of a current is unmixed, `h_P^M = Cab(c_(P,S), c_(P,S))|_(PM)`: on a left current `v` twice for
`D_v`, on a right current `g⁻¹` twice. A bank is read with one specified probe on the current shore, `g⁻¹` on the
right and the actual variant `v` on the left.

The local codes are the variants of the class code and the two maximal codes (`LocalCode`), with the entrance
exchanges pulled back (`variantFamily`). A variant is a placed exchange of the class code with the host chart of
`A_L`, hence a probe placement of the class code through `A_L` (`variantProbe`, by
`NativeProbeExchange.toProbePlacement`). The
probes of the local codes through `A_L` are the variants themselves and the probes of the maximal codes
(`localProbeL`); through `A_R` every copy of the class code has the probe `g⁻¹` (`localProbeR`). With these probes
the generic carriers of a strand (`railCarrier`) and of the currents of a bank (`bankCarrier`) are carriers of the
local family; their passages are `v` on `A_L` and the unmixed cable on a current. A carrier of the entrance
family pulled back along the forgetful function is a carrier of the local family, with the same passage for every
copy (`CodeFamily.Carrier.comapExchange`); so is a reader (`CodeFamily.Reader.comapExchange`), and the point flips
pull back (`pointFlips_comapExchange`). This gives the carrier `W` of a tag and its class readers on every copy
(`localCarrierW`, `localCarrierNameCarriers`), with the coactions of the class code (`localCarrierName_coactionMem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix

section Comap

variable {l r : ℕ} {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (E : ExchangeFamily D.residuePalette σ)
  (f : τ → σ)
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
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A carrier pulled back along a function of the codes** (Lemma 14.24): every index passes the letter
with the passage of its image; the exchanges of the pulled-back family are those of the images. -/
def CodeFamily.Carrier.comapExchange (P : (exchangeCodes D E M edge left right conjK keep finite).Carrier Y) :
    (exchangeCodes D (E.comap f) M edge left right conjK keep finite).Carrier Y where
  pass t := P.pass (f t)
  unitary t := P.unitary (f t)
  magic t := P.magic (f t)
  braid s t := P.braid (f s) (f t)

/-- **A reader pulled back along a function of the codes**: a reader of a carrier by the image of an index is a
reader of the pulled-back carrier by the index. -/
def CodeFamily.Reader.comapExchange {P : (exchangeCodes D E M edge left right conjK keep finite).Carrier Y} {t₀ : τ}
    (ρ : (exchangeCodes D E M edge left right conjK keep finite).Reader P (f t₀)) :
    (exchangeCodes D (E.comap f) M edge left right conjK keep finite).Reader
      (CodeFamily.Carrier.comapExchange D E f M edge left right conjK keep finite P) t₀ where
  proj := ρ.proj
  herm := ρ.herm
  orth := ρ.orth
  sum := ρ.sum
  natural t a c x := ρ.natural (f t) a c x

/-- **The point flips of a pulled-back code** (Lemma 13.19): a point of the image code passed by every exchange of the
family is passed by every exchange of the pulled-back family. -/
theorem pointFlips_comapExchange {t₀ : τ} {p : E.X (f t₀)}
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips (f t₀) p) :
    (exchangeCodes D (E.comap f) M edge left right conjK keep finite).PointFlips t₀ p :=
  fun t a i => flips (f t) a i

end Comap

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
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The local codes of the class variants. -/
abbrev VariantCode := LocalCode (ClassVariant D DL DR C)

/-- **The probe of a variant through `A_L`** (Lemma 14.24, `c_(v,A) = v`): the variant as a probe placement of the
class code. -/
def variantProbe (v : ClassVariant D DL DR C) :
    NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding false (entranceCodeWord .classCode) (entranceCodeChart D DL DR C .classCode) :=
  (Classical.choose v.property).toProbePlacement (entranceCodeChart_isometry D DL DR C .classCode)
    (tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode).reversedWord
    (entranceCodeChart_selfDual D DL DR C .classCode)
    ⟨(tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode).identity,
      (tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode).identityScale,
      (tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode).identityLive, by
        rw [(tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode).identityRead, Matrix.mul_one]⟩
    ⟨(tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode).copy,
      (tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode).copyScale,
      (tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode).copyLive,
      (tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode).copyRead⟩

/-- The passage of the variant probe is the variant. -/
theorem variantProbe_passage (v : ClassVariant D DL DR C) : (variantProbe D DL DR C fixed v).passage = v.val :=
  Classical.choose_spec v.property

/-- **The probes of the local codes through `A_L`** (for Lemma 14.32): each variant is its own probe; the maximal codes
have the probes of the typed probes at the source one. -/
def localProbeL : (c : VariantCode D DL DR C) →
    NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding false
      ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).word c)
      ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).chart c)
  | .inl v => variantProbe D DL DR C fixed v
  | .inr b => tableProbeL D DL DR C fixed (nativeSourceOne C.large) (LocalCode.forget (.inr b))

/-- **The probes of the local codes through `A_R`** (Lemma 14.24, `c_(v,B) = g⁻¹`): every copy of the class code
has the probe of the class code at the source one, the same for every variant. -/
def localProbeR (c : VariantCode D DL DR C) :
    NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true
      ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).word c)
      ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).chart c) :=
  tableProbeR D DL DR C fixed (nativeSourceOne C.large) (LocalCode.forget c)

/-- The passage of the left local probe at a variant is the variant. -/
theorem localProbeL_variant (v : ClassVariant D DL DR C) :
    (localProbeL D DL DR C ex opposite fixes probes fixed (.inl v)).passage = v.val :=
  variantProbe_passage D DL DR C fixed v

/-- The passage of the right local probe is the right code strand. -/
theorem localProbeR_passage (c : VariantCode D DL DR C) :
    (localProbeR D DL DR C ex opposite fixes probes fixed c).passage =
      codeStrandR D DL DR C (nativeSourceOne C.large) (LocalCode.forget c) :=
  tableProbeR_passage D DL DR C fixed (nativeSourceOne C.large) (LocalCode.forget c)

variable (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- The code family of the local codes. -/
abbrev localCodes : CodeFamily (VariantCode D DL DR C) :=
  exchangeCodes D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left right
    conjK keep finite

/-- **The strand `A_L` carries the local codes** (Lemma 14.24): the passage of the copy `D_v` is `v`. -/
abbrev localRailCarrierL : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
    (Fin q) :=
  railCarrier D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left right
    conjK keep finite DL.control (localProbeL D DL DR C ex opposite fixes probes fixed)

/-- **The strand `A_R` carries the local codes** (Lemma 14.24): the passage of every copy is `g⁻¹`. -/
abbrev localRailCarrierR : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
    (Fin q) :=
  railCarrier D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left right
    conjK keep finite DR.control (localProbeR D DL DR C ex opposite fixes probes fixed)

/-- The pass of the left local rail carrier at a variant is the variant. -/
theorem localRailCarrierL_variant (v : ClassVariant D DL DR C) :
    (localRailCarrierL D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite).pass (.inl v) =
      v.val :=
  localProbeL_variant D DL DR C ex opposite fixes probes fixed v

/-- **A current of `Bank_L` carries the local codes** (the unmixed code cable of a current): the passage of the
copy `D_v` is the unmixed cable of `v`, restricted to the carried atom chart of the current. -/
abbrev localBankCarrierL (x : DL.Label) :
    (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (Fin L.split.blockCount) :=
  bankCarrier D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left right
    conjK keep finite DL (localProbeL D DL DR C ex opposite fixes probes fixed) x

/-- **A current of `Bank_R` carries the local codes** (the unmixed code cable of a current): the passage of every
copy is the unmixed cable of `g⁻¹`, restricted to the carried atom chart of the current. -/
abbrev localBankCarrierR (y : DR.Label) :
    (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (Fin T.split.blockCount) :=
  bankCarrier D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge left right
    conjK keep finite DR (localProbeR D DL DR C ex opposite fixes probes fixed) y

/-- The pass of the left local bank carrier at a variant, in closed form. -/
theorem localBankCarrierL_variant (x : DL.Label) (v : ClassVariant D DL DR C) :
    (localBankCarrierL D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite x).pass (.inl v) =
      restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
        (mixedProbePassage v.val v.val) := by
  change restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
      (mixedProbePassage (localProbeL D DL DR C ex opposite fixes probes fixed (.inl v)).passage
        (localProbeL D DL DR C ex opposite fixes probes fixed (.inl v)).passage) = _
  rw [localProbeL_variant]
  rfl

variable (tag : RightCarryLabel period phasePeriod)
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

/-- **The carrier `W` of a tag carries the local codes** (Lemma 14.24: on the underlying carrier the matrix of a carry
is always `τ^(a)`): every copy of the class code passes `W` by the class passage. -/
abbrev localCarrierW : (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
    (carrierFine D DR) :=
  CodeFamily.Carrier.comapExchange D (entranceExchangeFamily D DL DR C ex opposite fixes probes) LocalCode.forget M edge
    left right conjK keep finite
    (entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U)

variable (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
  (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)

/-- **The orientations of the carrier `W` of a tag over the local codes** (Lemma 14.24: on `W : a → b` the copy
`D_(v_a)` is used on the input side of its action): the class reader of `W` and of its mate read by the copy `D_v`,
for any variant `v`, moved to the letter coordinates. -/
def localCarrierNameCarriers {n : ℕ} (v : ClassVariant D DL DR C)
    (V : Matrix (Fin n) (carrierFine D DR) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    NameCarriers (localCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite) n :=
  NameCarriers.ofCarrier
    (localCarrierW D DL DR C ex opposite fixes probes M edge left right conjK keep finite tag anchorR anchorL U)
    V iso coiso (.inl v)
    (CodeFamily.Reader.comapExchange D (entranceExchangeFamily D DL DR C ex opposite fixes probes) LocalCode.forget M
      edge left right conjK keep finite (t₀ := .inl v)
      (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
        (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL
          U)))
    (CodeFamily.Reader.comapExchange D (entranceExchangeFamily D DL DR C ex opposite fixes probes) LocalCode.forget M
      edge left right conjK keep finite (t₀ := .inl v)
      (carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL _
        (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL
          U)))
    True True
    (fun _ => carrierClassReader_readerLineFacts D DL DR C tag ex opposite fixes probes M edge left right conjK keep
      finite colR colL
      (entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U)
      (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL
        U))
    (fun _ => carrierMateClassReader_readerLineFacts D DL DR C tag ex opposite fixes probes M edge left right conjK
      keep finite colR colL
      (entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U)
      (entranceCarrierW_pass D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL
        U))
    (carrierName_cupLaws D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL
      anchorR anchorL U).1
    (carrierName_cupLaws D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite colR colL
      anchorR anchorL U).2

/-- **The coactions of the two orientations of the carrier `W` of a tag over the local codes are members**
(Lemma 14.24) of the local palette with extended coefficients, at the placement of the copy `D_v`:
the placement and the readers are those of the class code. -/
theorem localCarrierName_coactionMem {Ex : PlanarCounting.Statement.ExactFieldPresentation}
    (lift : D.presentation.field.K →+* Ex.K)
    (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)
    (rootW : D.presentation.field.K)
    (rootRead : D.presentation.field.complexEmbedding rootW = balancedCopyScale C.fine.width)
    (v : ClassVariant D DL DR C) {n : ℕ} (V : Matrix (Fin n) (carrierFine D DR) ℂ) (iso : Vᴴ * V = 1)
    (coiso : V * Vᴴ = 1) (o : Bool) :
    CoactionMem (ExchangeFamily.localPlacement
        (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) period lift keepLift (.inl v))
      (cond o ((packetLocalPlacement period lift keepLift (C.packetAt DL.control tag).val.cut).conj V iso coiso).mate
        ((packetLocalPlacement period lift keepLift (C.packetAt DL.control tag).val.cut).conj V iso coiso))
      ((localCarrierNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite tag anchorR
        anchorL U colR colL v V iso coiso).reader o).proj := by
  cases o
  · exact carrierName_coactionMem D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite lift
      keepLift rootW rootRead colR colL anchorR anchorL U V iso coiso false
  · exact carrierName_coactionMem D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite lift
      keepLift rootW rootRead colR colL anchorR anchorL U V iso coiso true

end Local

end SymPlGH.Record.Direct
