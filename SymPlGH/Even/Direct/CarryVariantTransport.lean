module

public import SymPlGH.Even.Direct.ClassVariants
public import SymPlGH.Even.Direct.Typed.TypedSlideLaws
public import SymPlGH.Even.Direct.EntranceLetterCarrier
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Problem.NativeRight.NativeRightFineHostPayments
public import SymPlGH.Problem.Native.NativeTransportedExchangeRigidity
public import SymPlGH.Core.ProbeCopyBlocks

/-!
# The permutation of the class variants attached to a right carry

Lemma 14.24, with Lemma 13.11 at the class
probe and the neutral physical `A` probe, before any rigidity conclusion.

For a right carry `X` with the passage `τ` of the class code `D_R` (Lemma 14.24) and the passage `p` of `A_L`
(Lemma 14.24), and `F_DA = (τ ⊗ 1)(1 ⊗ p)`, the transport of a variant `v` through `X` is the normalized partial
trace `σ_X(v) = |X|⁻¹ Tr_X (F_AD (v ⊗ 1_X) F_DA*)`. By Lemma 13.11 it satisfies
`F_AD (v ⊗ 1_X) = (1_X ⊗ σ_X(v)) F_DA` and is placed; the slide transports both unit flips and both COPY laws
(`TypedReferenceNatural.transport_copyFirst`, `.transport_copySecond`), so `σ_X(v)` is again a
variant. By its defining equation
the transport is injective, so it permutes the finite set of variants.

* `NativeProbeExchange.ofSlide`: the exchange after a letter, placed, as a probe exchange.
* `carryClassPass`, `carryLeftPass`: the passages `τ` and `p` of the carry of a tag.
* `carryVariantMap`: the transport `σ_X` on matrices; `carryVariantMap_slide_mem`: the defining
equation of the transport and membership.
* `carryVariant`, `carryVariant_injective`, `carryVariantPerm`: the permutation of the variants.
* `codeStrandL_classCode_eq`, `carryVariantMap_sourceVariant`, `carryVariantPerm_sourceVariant`: the carry
  sends the variant `v_a` of its first source to the variant `v_b` of its last source. The source cube of the carry,
  restricted on `A_R` to the neutral class chart, is the slide from `v_a` to `v_b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.NativeProbeExchange

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {A B X I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
  [Nonempty X] [DecidableEq I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {u : Fin a → Bool} {v : Fin b → Bool}
  {Q : NativePacketCut R emb u 0 A} {S : NativePacketCut R emb v 0 B}
  {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {T : Matrix (B × A) (A × B) ℂ}

/-- **The exchange after a letter is a placed probe exchange** (Lemmas 13.11 and 14.24; it is actual and has
both flips and both COPY equations): for a placed exchange `E` of two codes, passages `f`, `g` of the
codes through a letter natural for their COPYs, and a unitary `T` with the slide `F_SQ (E ⊗ 1) = (1 ⊗ T) F_QS`,
placed between the two orders of the code cuts. -/
def ofSlide (E : NativeProbeExchange R emb u v Q.chart S.chart)
    (control : CheckerboardEncoderControl R side colour emb)
    (lawsF : CheckerboardBlockProjections f) (lawsG : CheckerboardBlockProjections g)
    (slide : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) E.exchange T)
    (iso : Tᴴ * T = 1) (coiso : T * Tᴴ = 1) (paid : (Q.tensor S).PaidMap (S.tensor Q) T) :
    NativeProbeExchange R emb u v Q.chart S.chart :=
  let units := slide.transport_exchangeUnits lawsF.unitary.2 lawsG.unitary.2 lawsF.rowSum lawsG.rowSum E.units
  let backUnits := (slide.inverse E.coiso iso).transport_exchangeUnits lawsG.unitary.2 lawsF.unitary.2
    lawsG.rowSum lawsF.rowSum (E.adjoint control).units
  let placed := paid.unitaryExchangePlacement iso coiso units
  { exchange := T
    iso := iso
    coiso := coiso
    copyLeft := slide.transport_copyFirst lawsF.unitary lawsG.unitary
      ((matrixPassNatural_copyProduct_iff f).mpr lawsF.rowProduct) E.copyLeft
    copyRight := slide.transport_copySecond lawsF.unitary lawsG.unitary E.coiso iso coiso
      ((matrixPassNatural_copyProduct_iff g).mpr lawsG.rowProduct) (E.adjoint control).copyLeft (by
        intro w
        ext i j
        simpa only [Matrix.sum_apply, passageBlock, Matrix.one_apply] using backUnits.first i w j)
    units := units
    placement := placed.placement
    scale := placed.scale
    scaleLive := placed.scaleLive
    read := placed.read }

end SymPlGH.TwoSorted.NativeProbeExchange

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
  SymPlGH.Envelope
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- **The passage of the class code through the carry of a tag** (for Lemma 14.24): the class restriction of the
physical passage of `A_R`. -/
def carryClassPass (tag : RightCarryLabel period phasePeriod) :=
  rightCarryClassPassage (DR.control.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader DL.control tag).chart)
    (C.packetAt DL.control tag).val.right.operator

/-- **The passage of `A_L` through the carry of a tag** (for Lemma 14.24). -/
def carryLeftPass (tag : RightCarryLabel period phasePeriod) :=
  (C.packetAt DL.control tag).val.left.operator

/-- **The transport of a variant through the carry of a tag** (for Lemma 14.24): the normalized partial
trace of `F_AD (v ⊗ 1_X) F_DA*` over the letter. -/
def carryVariantMap (tag : RightCarryLabel period phasePeriod) (v : Matrix (Fin q × Fine) (Fine × Fin q) ℂ) :
    Matrix (Fin q × Fine) (Fine × Fin q) ℂ :=
  (Fintype.card Fine : ℂ)⁻¹ •
    traceFirstFactor (successiveCablePassage (carryLeftPass D DL DR C tag) (carryClassPass D DL DR C tag) *
      (v ⊗ₖ (1 : Matrix Fine Fine ℂ)) *
      (successiveCablePassage (carryClassPass D DL DR C tag) (carryLeftPass D DL DR C tag))ᴴ)

/-- The class pass of a carry has checkerboard block projections. -/
theorem carryClassPass_blocks (tag : RightCarryLabel period phasePeriod) :
    CheckerboardBlockProjections (carryClassPass D DL DR C tag) :=
  (C.exists_originalRightNeutralCarryPassage DL.control tag).2.1

/-- The left pass of a carry has checkerboard block projections. -/
theorem carryLeftPass_blocks (tag : RightCarryLabel period phasePeriod) :
    CheckerboardBlockProjections (carryLeftPass D DL DR C tag) :=
  (C.packetAt DL.control tag).val.left.blocks

set_option maxHeartbeats 700000 in
/-- **The transport of a variant satisfies the defining equation of the transport and is a variant** (for
Lemma 14.24). -/
theorem carryVariantMap_slide_mem
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (tag : RightCarryLabel period phasePeriod) {v : Matrix (Fin q × Fine) (Fine × Fin q) ℂ}
    (hv : v ∈ classVariants D DL DR C) :
    TypedReferenceNatural (successiveCablePassage (carryClassPass D DL DR C tag) (carryLeftPass D DL DR C tag))
        (successiveCablePassage (carryLeftPass D DL DR C tag) (carryClassPass D DL DR C tag)) v
        (carryVariantMap D DL DR C tag v) ∧
      carryVariantMap D DL DR C tag v ∈ classVariants D DL DR C := by
  obtain ⟨E, rfl⟩ := hv
  have : Nonempty Fine := entranceCodeType_nonempty D DL DR .classCode
  have : Nonempty (EntranceCodeType D (L := L) (T := T) DR .classCode) := entranceCodeType_nonempty D DL DR .classCode
  let U₀ := tableProbeL D DL DR C fixed (nativeSourceOne C.large) .classCode
  let Q := NativeProbePlacement.identityCut U₀
  let Lc := (C.packetAt DL.control tag).val.cut
  obtain ⟨-, blocks, -, paid, -⟩ := C.exists_originalRightNeutralCarryPassage DL.control tag
  have code : (C.originalNeutralCarryReader DL.control tag).chart = D.classCodeChart DR C :=
    D.originalNeutralCarryReader_chart_classCode DR C DL.control tag
  have lawsF : CheckerboardBlockProjections (carryClassPass D DL DR C tag) := blocks
  have lawsG := carryLeftPass_blocks D DL DR C tag
  have F : (Q.tensor Lc).PaidMap (Lc.tensor Q) (carryClassPass D DL DR C tag) :=
    (CodeLetterRead.ofPaid Lc (C.originalNeutralCarryReader DL.control tag) paid blocks).toPaid Lc Q rfl code.symm
  have G : (DL.control.hostPacketCut.tensor Lc).PaidMap (Lc.tensor DL.control.hostPacketCut)
      (carryLeftPass D DL DR C tag) :=
    (C.packetAt DL.control tag).val.left.paid DL.control
  have H : (Q.tensor DL.control.hostPacketCut).PaidMap (DL.control.hostPacketCut.tensor Q) E.exchange :=
    D.paidExchange (Q := Q) (S := DL.control.hostPacketCut) E
  have inverse := D.paidCodeExchange_inverseEndBraid DR.control F G H lawsF lawsG E.iso E.coiso E.copyLeft
    E.copyRight E.units (D.paidProbeCopy U₀ rfl) DL.control.paidHostCopy rfl rfl (finite _ _)
  obtain ⟨⟨placed⟩, iso, coiso, slide⟩ := D.exists_paidTransportedCodeExchange_of_inverseBraid DR.control F G H
    lawsF lawsG E.iso E.coiso (probeExchange_reflection E.exchange E.iso E.coiso E.copyLeft E.copyRight) inverse
  have slide' : TypedReferenceNatural
      (successiveCablePassage (carryClassPass D DL DR C tag) (carryLeftPass D DL DR C tag))
      (successiveCablePassage (carryLeftPass D DL DR C tag) (carryClassPass D DL DR C tag)) E.exchange
      (carryVariantMap D DL DR C tag E.exchange) := slide
  have iso' : (carryVariantMap D DL DR C tag E.exchange)ᴴ * carryVariantMap D DL DR C tag E.exchange = 1 := iso
  have coiso' : carryVariantMap D DL DR C tag E.exchange * (carryVariantMap D DL DR C tag E.exchange)ᴴ = 1 := coiso
  have placed' : (Q.tensor DL.control.hostPacketCut).PaidMap (DL.control.hostPacketCut.tensor Q)
      (carryVariantMap D DL DR C tag E.exchange) := placed
  exact ⟨slide', ⟨NativeProbeExchange.ofSlide (Q := Q) (S := DL.control.hostPacketCut) E DL.control lawsF lawsG
    slide' iso' coiso' placed', rfl⟩⟩

/-- **The transport of a variant through the carry of a tag** (for Lemma 14.24). -/
def carryVariant
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (tag : RightCarryLabel period phasePeriod) (v : ClassVariant D DL DR C) : ClassVariant D DL DR C :=
  ⟨carryVariantMap D DL DR C tag v.val, (carryVariantMap_slide_mem D DL DR C fixed finite tag v.property).2⟩

/-- **The transport through a carry is injective** (for Lemma 14.24): by its defining equation, since the two
passages of the letter are unitary and the letter is not zero. -/
theorem carryVariant_injective
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (tag : RightCarryLabel period phasePeriod) : Function.Injective (carryVariant D DL DR C fixed finite tag) := by
  intro v w h
  have : Nonempty Fine := entranceCodeType_nonempty D DL DR .classCode
  have sv := (carryVariantMap_slide_mem D DL DR C fixed finite tag v.property).1
  have sw := (carryVariantMap_slide_mem D DL DR C fixed finite tag w.property).1
  have eq : carryVariantMap D DL DR C tag v.val = carryVariantMap D DL DR C tag w.val := congrArg Subtype.val h
  have unitF := (carryClassPass_blocks D DL DR C tag).unitary
  have unitG := (carryLeftPass_blocks D DL DR C tag).unitary
  have cable := successiveCablePassage_unitary (carryLeftPass D DL DR C tag) (carryClassPass D DL DR C tag)
    unitG.1 unitG.2 unitF.1 unitF.2
  unfold TypedReferenceNatural at sv sw
  rw [eq, ← sw] at sv
  have cancel := congrArg (fun M => (successiveCablePassage (carryLeftPass D DL DR C tag)
    (carryClassPass D DL DR C tag))ᴴ * M) sv
  simp only [← Matrix.mul_assoc, cable.1, Matrix.one_mul] at cancel
  obtain ⟨x⟩ := (inferInstance : Nonempty Fine)
  have key : ∀ (i : Fin q × Fine) (j : Fine × Fin q), v.val i j = w.val i j := fun i j => by
    have h := congrFun (congrFun cancel (i, x)) (j, x)
    change v.val i j * (1 : Matrix Fine Fine ℂ) x x = w.val i j * (1 : Matrix Fine Fine ℂ) x x at h
    rwa [Matrix.one_apply_eq, mul_one, mul_one] at h
  exact Subtype.ext (funext fun i => funext fun j => key i j)

/-- **The variant of a source is the restriction of its crossing** (for Lemma 14.24): `v_t = (1 ⊗ Vᴴ) s_t (V ⊗ 1)`,
with `V` the neutral class chart of `A_R`. -/
theorem codeStrandL_classCode_eq (t : NativeSourceUnit period phasePeriod) :
    codeStrandL D DL DR C t .classCode =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (FramedProductData.rightCarryChartForControl (half := 1) D DR.control
          C.positive C.hadamard C.fine C.fine).neutralChartᴴ) *
        (checkerboardSourceCrossing (C.source DL.control t).matrix *
          ((FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
            C.fine).neutralChart ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
  change (restrictProbePassage (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive
    C.hadamard C.fine C.fine).neutralChart (checkerboardSourceCrossing (C.source DL.control t).matrixᴴ))ᴴ = _
  rw [restrictProbePassage_eq_compression, checkerboardSourceCrossing_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mul_assoc]

set_option maxHeartbeats 1100000 in
/-- **A carry transports the variant of its first source to the variant of its last source**
(Lemma 14.24: `σ_X(v_a) = v_b` by the source cube restricted to `D` on the `B` strand).
The source cube of the carry, restricted on the strand `A_R` to the neutral class chart, is the slide of the
letter past `D_R` and `A_L` from `v_a` to `v_b`; the exchange after a slide is unique. -/
theorem carryVariantMap_sourceVariant
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (tag : RightCarryLabel period phasePeriod) :
    carryVariantMap D DL DR C tag (codeStrandL D DL DR C tag.start .classCode) =
      codeStrandL D DL DR C tag.finish .classCode := by
  have : Nonempty Fine := entranceCodeType_nonempty D DL DR .classCode
  obtain ⟨first, -, -, -, -⟩ := C.exists_originalRightNeutralCarryPassage DL.control tag
  let V := (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
    C.fine).neutralChart
  have hE : DR.control.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader DL.control tag).chart = V := by
    have code : (C.originalNeutralCarryReader DL.control tag).chart =
        physicalPinChart (singleHostNumbering (FieldReaderCycle.rightCarryColour q q)) * V := by
      rw [C.originalNeutralCarryReader_chart DL.control tag]
      exact congrArg (_ * ·) ((D.neutralChart_rightCarryChartForControl DR C _ _).trans
        (D.neutralChart_rightCarryChartForControl DR C 1 C.fine).symm)
    change (physicalPinChart (singleHostNumbering (FieldReaderCycle.rightCarryColour q q)))ᴴ *
      (C.originalNeutralCarryReader DL.control tag).chart = V
    rw [code, ← Matrix.mul_assoc, physicalPinChart_isometry, Matrix.one_mul]
  have unitF := (carryClassPass_blocks D DL DR C tag).unitary
  have unitW := ((C.packetAt DL.control tag).val.right.blocks).unitary
  have unitG := (carryLeftPass_blocks D DL DR C tag).unitary
  have firstV : (C.packetAt DL.control tag).val.right.operatorᴴ * ((1 : Matrix Fine Fine ℂ) ⊗ₖ V) =
      (V ⊗ₖ (1 : Matrix Fine Fine ℂ)) * (carryClassPass D DL DR C tag)ᴴ := by
    rw [← hE]
    exact first
  have natE : MatrixPassNatural (carryClassPass D DL DR C tag) (C.packetAt DL.control tag).val.right.operator V := by
    unfold MatrixPassNatural
    calc (C.packetAt DL.control tag).val.right.operator * (V ⊗ₖ (1 : Matrix Fine Fine ℂ))
        = (C.packetAt DL.control tag).val.right.operator *
            ((V ⊗ₖ (1 : Matrix Fine Fine ℂ)) * ((carryClassPass D DL DR C tag)ᴴ * carryClassPass D DL DR C tag)) := by
          rw [unitF.1, Matrix.mul_one]
      _ = ((C.packetAt DL.control tag).val.right.operator * (C.packetAt DL.control tag).val.right.operatorᴴ) *
            ((1 : Matrix Fine Fine ℂ) ⊗ₖ V) * carryClassPass D DL DR C tag := by
          rw [← Matrix.mul_assoc (V ⊗ₖ (1 : Matrix Fine Fine ℂ)), ← firstV]
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Fine Fine ℂ) ⊗ₖ V) * carryClassPass D DL DR C tag := by
          rw [unitW.2, Matrix.one_mul]
  have natEh : MatrixPassNatural (C.packetAt DL.control tag).val.right.operator (carryClassPass D DL DR C tag) Vᴴ := by
    unfold MatrixPassNatural
    have h := congrArg Matrix.conjTranspose firstV
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one] at h
    exact h.symm
  have before : TypedReferenceNatural
      (successiveCablePassage (carryClassPass D DL DR C tag) (carryLeftPass D DL DR C tag))
      (successiveCablePassage (C.packetAt DL.control tag).val.right.operator (carryLeftPass D DL DR C tag))
      (V ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) (V ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) :=
    natE.kronecker (MatrixPassNatural.one (carryLeftPass D DL DR C tag))
  have cube : TypedReferenceNatural
      (successiveCablePassage (C.packetAt DL.control tag).val.right.operator (carryLeftPass D DL DR C tag))
      (successiveCablePassage (carryLeftPass D DL DR C tag) (C.packetAt DL.control tag).val.right.operator)
      (checkerboardSourceCrossing (C.source DL.control tag.start).matrix)
      (checkerboardSourceCrossing (C.source DL.control tag.finish).matrix) :=
    (C.packetAt DL.control tag).val.cube
  have after : TypedReferenceNatural
      (successiveCablePassage (carryLeftPass D DL DR C tag) (C.packetAt DL.control tag).val.right.operator)
      (successiveCablePassage (carryLeftPass D DL DR C tag) (carryClassPass D DL DR C tag))
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Vᴴ) ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Vᴴ) :=
    (MatrixPassNatural.one (carryLeftPass D DL DR C tag)).kronecker natEh
  have restricted := (before.trans cube).trans after
  have restricted' : TypedReferenceNatural
      (successiveCablePassage (carryClassPass D DL DR C tag) (carryLeftPass D DL DR C tag))
      (successiveCablePassage (carryLeftPass D DL DR C tag) (carryClassPass D DL DR C tag))
      (codeStrandL D DL DR C tag.start .classCode) (codeStrandL D DL DR C tag.finish .classCode) := by
    rw [codeStrandL_classCode_eq, codeStrandL_classCode_eq]
    exact restricted
  have slide := (carryVariantMap_slide_mem D DL DR C fixed finite tag
    (codeStrandL_classCode_mem D DL DR C tag.start)).1
  have onto := (successiveCablePassage_unitary (carryClassPass D DL DR C tag) (carryLeftPass D DL DR C tag)
    unitF.1 unitF.2 unitG.1 unitG.2).2
  exact slide.target_unique restricted' onto

/-- **The permutation of the variants attached to the carry of a tag** (Lemma 14.24). -/
def carryVariantPerm
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (tag : RightCarryLabel period phasePeriod) : Equiv.Perm (ClassVariant D DL DR C) :=
  haveI : Finite (ClassVariant D DL DR C) := (classVariants_finite D DL DR C finite).to_subtype
  Equiv.ofBijective (carryVariant D DL DR C fixed finite tag)
    (Finite.injective_iff_bijective.mp (carryVariant_injective D DL DR C fixed finite tag))

/-- **The carry permutes the variants from source to source**: the permutation of a carry sends the variant of its
first source to the variant of its last source. -/
theorem carryVariantPerm_sourceVariant
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (tag : RightCarryLabel period phasePeriod) :
    carryVariantPerm D DL DR C fixed finite tag (sourceVariant D DL DR C tag.start) =
      sourceVariant D DL DR C tag.finish :=
  Subtype.ext (carryVariantMap_sourceVariant D DL DR C fixed finite tag)

end SymPlGH.Record.Direct
