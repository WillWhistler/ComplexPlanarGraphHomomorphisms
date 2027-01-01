module

public import SymPlGH.Core.EnvelopeFieldReading
public import SymPlGH.Core.FusedCarryReadingSlide
public import SymPlGH.Core.RightRatioReadingMerge
public import SymPlGH.Core.FieldDecoderEnvelopeSlide
public import SymPlGH.Even.Direct.RowFieldLetter
public import SymPlGH.Problem.Field.FieldEnvelopeOwnPassage
public import SymPlGH.Problem.NativeSource.NativeSourceUnitSign
public import SymPlGH.Problem.FramedTranspose
public import SymPlGH.Even.Direct.FieldDecoderColumn

@[expose] public section

attribute [local simp] Function.swap

/-!
# The field factor of a row decoder

See Lemmas 14.13 and 14.20. A
left field of the datum is a right field of the transposed datum, decoded there at the units `-u`, `-1` (Lemma 14.13:
the mirror crossing at `u` is the crossing of the transposed datum at `-u`). Its field reading is `K S^*`: `K` the
class inclusion of the field, `S = J_b^* V` the envelope of its field range `V` in the chart `J_b` of a current of
`Bank_R` containing it.

* `transposedLeftCycle_block`: the left four-cycle of the transposed datum at `(-u, -1)`, normalized, is the mirror
  rectangle of `(u, 1)` of the datum.
* `EvenTableLetters.rowFieldReading_own`: the own square of `K S^*` for the passage of `A_L` through the current.
* `EvenTableLetters.rowFieldReading_slide`: the slide of `K S^*` through the passage of `A_R` along the mirror
  rectangle of `(u, 1)`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "PT" => D.transpose.presentation

omit [Nonempty (Fin q)] in
/-- **The left four-cycle of the transposed datum is the mirror rectangle of the datum** (Lemma 14.13): normalized, the
left charged cycle of the transposed datum at the negated units `(-u, -1)` has, from `y` to `v`, the block of the mirror
rectangle of `(u, 1)` of the datum. -/
theorem transposedLeftCycle_block (divides : phasePeriod ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (hadamard : (Matrix.of fun i j => embed (D.presentation.block i j)).IsHadamard)
    (u w : NativeSourceUnit period phasePeriod) (v y : Fin q) :
    passageBlock ((q : ℂ)⁻¹ • leftChargedCycleMatrix (P := PT) embed (u.negate divides).val (w.negate divides).val)
        v y =
      rightRatioBlock (leftPowerSourceMatrix (P := D.presentation) embed u.val.val)
        (leftPowerSourceMatrix (P := D.presentation) embed w.val.val) v y := by
  have torsionT : ∀ i j, (PT).block i j ^ period = 1 := fun i j => by rw [D.transpose_block]; exact torsion j i
  have hadamardT : (Matrix.of fun i j => embed ((PT).block i j)).IsHadamard := by
    have h : (Matrix.of fun i j => embed ((PT).block i j)) = (Matrix.of fun i j => embed (D.presentation.block i j))ᵀ := by
      ext i j
      simp only [Matrix.of_apply, Matrix.transpose_apply, D.transpose_block]
    rw [h]
    exact hadamard.transpose
  have negU : leftPowerSourceMatrix (P := PT) embed (u.negate divides).val.val =
      (leftPowerSourceMatrix (P := PT) embed u.val.val).map (starRingEnd ℂ) :=
    NativeSourceUnit.negate_matrix divides torsionT hadamardT u
  have negW : leftPowerSourceMatrix (P := PT) embed (w.negate divides).val.val =
      (leftPowerSourceMatrix (P := PT) embed w.val.val).map (starRingEnd ℂ) :=
    NativeSourceUnit.negate_matrix divides torsionT hadamardT w
  have vector (i : Fin q) :
      leftChargedCycleVector (P := PT) embed (u.negate divides).val (w.negate divides).val y v i =
        poweredRightRatio (leftPowerSourceMatrix (P := D.presentation) embed u.val.val)
          (leftPowerSourceMatrix (P := D.presentation) embed w.val.val) y v i := by
    have hu := congrFun (congrFun negU y) i
    have hw := congrFun (congrFun negW v) i
    simp only [leftPowerSourceMatrix, leftPowerRows, Matrix.of_apply, Matrix.map_apply] at hu hw
    simp only [leftChargedCycleVector, poweredRightRatio, leftPowerSourceMatrix, leftPowerRows, Matrix.of_apply]
    rw [hu, hw, D.transpose_block, D.transpose_block]
    simp
    rfl
  ext a b
  simp only [rightRatioBlock, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul]
  change (q : ℂ)⁻¹ * (passageBlock (leftChargedCycleMatrix (P := PT) embed (u.negate divides).val
    (w.negate divides).val) v y a b) = _
  rw [leftChargedCycleMatrix_block]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, vector]

omit [Nonempty (Fin q)] in
/-- **The class reading of the field slides along the mirror rectangle** (Lemma 14.13): when every
left ratio of the transposed datum at `(-u, -1)` lies in the range of the class inclusion `K` of the field or is
orthogonal to it, `K` slides through the restricted left four-cycle of the transposed datum along the mirror rectangle
of `(u, 1)` of the datum. -/
theorem fieldClass_rightRatioSlide (divides : phasePeriod ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (hadamard : (Matrix.of fun i j => embed (D.presentation.block i j)).IsHadamard)
    (u w : NativeSourceUnit period phasePeriod) {Y : Type} [Fintype Y] [DecidableEq Y] (K : Matrix (Fin q) Y ℂ)
    (kIso : Kᴴ * K = 1)
    (support : ∀ x z, (K * Kᴴ) *ᵥ poweredLeftRatio (leftPowerSourceMatrix (P := PT) embed (u.negate divides).val.val)
        (leftPowerSourceMatrix (P := PT) embed (w.negate divides).val.val) x z =
        poweredLeftRatio (leftPowerSourceMatrix (P := PT) embed (u.negate divides).val.val)
          (leftPowerSourceMatrix (P := PT) embed (w.negate divides).val.val) x z ∨
      (K * Kᴴ) *ᵥ poweredLeftRatio (leftPowerSourceMatrix (P := PT) embed (u.negate divides).val.val)
        (leftPowerSourceMatrix (P := PT) embed (w.negate divides).val.val) x z = 0)
    (v y : Fin q) :
    rightRatioBlock (leftPowerSourceMatrix (P := D.presentation) embed u.val.val)
        (leftPowerSourceMatrix (P := D.presentation) embed w.val.val) v y * K =
      K * passageBlock (restrictProbePassage K ((q : ℂ)⁻¹ •
        leftChargedCycleMatrix (P := PT) embed (u.negate divides).val (w.negate divides).val)) v y := by
  rw [← transposedLeftCycle_block divides torsion hadamard u w v y, restrictProbePassage_block]
  have hb : passageBlock ((q : ℂ)⁻¹ • leftChargedCycleMatrix (P := PT) embed (u.negate divides).val
      (w.negate divides).val) v y =
      (q : ℂ)⁻¹ • Matrix.vecMulVec (poweredLeftRatio (leftPowerSourceMatrix (P := PT) embed (u.negate divides).val.val)
        (leftPowerSourceMatrix (P := PT) embed (w.negate divides).val.val) y v)
        (star (poweredLeftRatio (leftPowerSourceMatrix (P := PT) embed (u.negate divides).val.val)
          (leftPowerSourceMatrix (P := PT) embed (w.negate divides).val.val) y v)) := by
    ext a b
    rfl
  rw [hb, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_slide_of_support K kIso _ (support y v)]

omit [Nonempty (Fin q)] in
/-- **The field rows read through a current of `Bank_R`** (Lemmas 14.13 and 14.20): the reading `K S^*` of the
field against the chart of the current, scaled by `√w √m`, is the field rows on the two pins of the current, the chart
of the current containing the field range. -/
theorem rowField_read {Kf : Type} [Field Kf] {conj : Kf →+* Kf} {kembed : Kf →+* ℂ}
    {rows : Fin q → Fin q × Fin q → Kf} {mass : ℕ}
    (chart : FieldReaderClassChart conj rows mass) [Fintype (FieldReaderClass rows)]
    (positive : 0 < mass) {Atom : Type} [Fintype Atom] (bankR : Matrix (Fin q × Fin q) Atom ℂ)
    (contained : bankR * bankRᴴ * fieldRangeInclusion kembed rows mass = fieldRangeInclusion kembed rows mass)
    (x : Fin q) (z : Fin 2 → Fin q ⊕ Fin q) :
    kembed (∑ p : Fin q × Fin q,
        if z = physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q) p then rows x p else 0) =
      ((Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ)) *
        ((fieldClassInclusion chart kembed * (bankRᴴ * fieldRangeInclusion kembed rows mass)ᴴ) *
          (physicalPinChart (physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q)) * bankR)ᴴ) x z := by
  set V := fieldRangeInclusion kembed rows mass
  set pins := physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q)
  have hV : Vᴴ * (bankR * bankRᴴ) = Vᴴ := by
    have e := congrArg Matrix.conjTranspose contained
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
  have reduce : (fieldClassInclusion chart kembed * (bankRᴴ * V)ᴴ) * (physicalPinChart pins * bankR)ᴴ =
      (fieldClassInclusion chart kembed * Vᴴ) * (physicalPinChart pins)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc bankR, ← Matrix.mul_assoc Vᴴ, hV, ← Matrix.mul_assoc]
  have wLive : (Real.sqrt (chart.width : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr chart.width_pos)).ne'
  have mLive : (Real.sqrt (mass : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive)).ne'
  rw [reduce, Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fieldClassInclusion_mul_rangeInclusion]
  simp only [Matrix.conjTranspose_apply, physicalPinChart, Matrix.of_apply]
  split_ifs with hp
  · rw [star_one, mul_one]
    field_simp
  · rw [map_zero, star_zero, mul_zero, mul_zero]

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The own square of the row field reading** (Section 14): when the chart of the current contains the field range
`V` and the mixed cable of the mirror crossings carries `V` with the copied columns `K^* e_i`, the reading `K S^*` is
fixed by the diagonal block of the passage of `A_L` through the current at its colour and killed by the others. -/
theorem rowFieldReading_own {y : DR.Label} {u : NativeSourceUnit period phasePeriod} (fl : E.RowFieldLetter y u)
    {Y : Type} [Fintype Y] [DecidableEq Y] (K : Matrix (Fin q) Y ℂ) (V : Matrix (Fin q × Fin q) Y ℂ)
    (contained : T.carriedAtomProbeChart y.selected.representative DR.root *
      (T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ * V = V)
    (vSlide : ∀ a i, passageBlock (mixedProbePassage
        (checkerboardSourceCrossing ((C.source DL.control u).mirrorSource DL.control).matrix)
        (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix))
        a i * V =
      V * passageBlock (restrictProbePassage V (mixedProbePassage
        (checkerboardSourceCrossing ((C.source DL.control u).mirrorSource DL.control).matrix)
        (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)))
        a i)
    (copied : ∀ a i, passageBlock (restrictProbePassage V (mixedProbePassage
        (checkerboardSourceCrossing ((C.source DL.control u).mirrorSource DL.control).matrix)
        (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)))
        a i *ᵥ Kᴴ.col i = if a = i then Kᴴ.col i else 0)
    (j i : Fin q) :
    (K * ((T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ * V)ᴴ) j ᵥ*
        passageBlock (packetPassage fl.packet false).operator j i =
      if i = j then (K * ((T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ * V)ᴴ) i else 0 := by
  refine decoderRows_own_of_columns _ (packetPassage fl.packet false).blocks _ (fun a i => ?_) j i
  change passageBlock fl.packet.left.operator a i *ᵥ _ = _
  rw [fl.opposite]
  exact envelopeField_ownColumns _ V K _ contained vSlide copied a i

/-- **The slide of the row field reading** (Lemmas 14.13 and 14.20): when the own passage of the current carries
the envelope `S` as the field passage `F`, and the reading `K` slides through `F` along the mirror rectangle `Q`, the
reading `K S^*` slides through the passage of `A_R` through the current along `Q`. -/
theorem rowFieldReading_slide {y : DR.Label} {u : NativeSourceUnit period phasePeriod} (fl : E.RowFieldLetter y u)
    {Y : Type} [Fintype Y] [DecidableEq Y] (K : Matrix (Fin q) Y ℂ) (V : Matrix (Fin q × Fin q) Y ℂ)
    (F : Matrix (Y × Fin q) (Fin q × Y) ℂ) (fBlocks : CheckerboardBlockProjections F)
    (Q : Fin q → Fin q → Matrix (Fin q) (Fin q) ℂ)
    (sSlide : ∀ z x, passageBlock (checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)
        (T.carriedAtomProbeChart y.selected.representative DR.root)) z x *
          ((T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ * V) =
      ((T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ * V) * passageBlock F z x)
    (kSlide : ∀ v y, Q v y * K = K * passageBlock F v y) (v w : Fin q) :
    Q v w * (K * ((T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ * V)ᴴ) =
      (K * ((T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ * V)ᴴ) *
        passageBlock (packetPassage fl.packet true).operator v w := by
  have ownBlocks := fl.packet.right.blocks
  rw [fl.own] at ownBlocks
  have key := envelopeField_slide _ V K _ F Q sSlide ownBlocks.hermitian fBlocks.hermitian kSlide v w
  rw [← fl.own] at key
  exact key

end EvenTableLetters

end SymPlGH.Record.Direct
