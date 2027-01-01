module

public import SymPlGH.Even.Direct.RowDatum
public import SymPlGH.Even.Direct.RowFieldState
public import SymPlGH.Even.Direct.FieldClassRowTable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The field reading of a row vertex from the transposed datum

See Lemmas 14.13 and 14.20. A left
field of the datum is a right field of the transposed datum, decoded there at the units `-u`, `-1`. Its selected
field packet in the transposed datum gives the class inclusion `K` with the left ratio supports, the field range `V`
kept by the mixed cable of the two crossings, and a current `y` of `Bank_R` whose chart contains `V`. The reading
`κ = √w √m K S^*` of the field through the envelope `S` of `V` in the chart of `y` has, on the letter of the field
current on the path `u → 1`, the own square of `A_L`, the slide of `A_R` along the mirror rectangle of `(u, 1)`, and a
placed matrix in the field of the datum. The exchanged field state on the current `y` (`rowFieldState`) is a paid state
on which the reading `κ` is a nonzero multiple of the field.

* `EvenTableLetters.exists_rowFieldReading`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped BigOperators Matrix Classical

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "embedT" => D.transpose.presentation.field.complexEmbedding
local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "pinsR" => physicalChannelNumbering (FieldReaderCycle.rightCarryColour q q)
local notation "PT" => D.transpose.presentation
local notation "RT" => D.transpose.residuePalette
local notation "HT" => Matrix.of (fun x y => embed (D.transpose.presentation.block x y))
local notation "host" => neutralChannelWord false

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The field reading of a row vertex** (Lemmas 14.13 and 14.20): for a left field of the
datum, read as a right field `mark` of the transposed datum and decoded there at the units `-u`, `-1`, there are a
current `y` of `Bank_R` and a reading `κ` of the field through the envelope of its range in the chart of `y`, with its
placed matrix in the field of the datum (the field rows of `(-u, -1)` at the pins of the two ports), the own square of
the passage of `A_L` through the letter of the field current on `u → 1`, the slide of the passage of `A_R` along the
mirror rectangle of `(u, 1)`, and a paid field state on the current on which `κ` reads a nonzero multiple of the
field. -/
theorem exists_rowFieldReading (u : NativeSourceUnit period phasePeriod) {entry : ℕ}
    (divides : phasePeriod ∣ period) (torsionP : ∀ i j, D.presentation.block i j ^ period = 1)
    (hadamardP : D.presentation.complexMatrix.IsHadamard)
    (leftControlT : CheckerboardEncoderControl RT false LC embed)
    (rightControlT : CheckerboardEncoderControl RT true RC embed)
    {U : Type} (sourcesT : U → PlacedCheckerboardSource RT false true LC RC embed) (a b : U)
    (aSource : (sourcesT a).matrix = leftPowerSourceMatrix (P := PT) embed (u.negate divides).val.val)
    (bSource : (sourcesT b).matrix =
      leftPowerSourceMatrix (P := PT) embed ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate
          divides).val.val)
    (conj : (PT).field.K →+* (PT).field.K) (mirror : MarkedMirrorPlacement RT)
    (mark : Fin (PT).rightFields.length)
    (order : 0 < q) (entryPositive : 0 < entry) (periodPositive : 0 < period)
    (entryDivides : entry ∣ period) (leftDivides : (RT).leftOrder ∣ period) (rightDivides : (RT).rightOrder ∣ period)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, (PT).block x y ^ (mirror.period-1) = conj ((PT).block x y))
    (left : ∀ j x, (PT).leftFields.get (mirror.leftLabel j) x = conj ((PT).leftFields.get j x))
    (right : ∀ j y, (PT).rightFields.get (mirror.rightLabel j) y = conj ((PT).rightFields.get j y))
    (hadamard : (HT).IsHadamard) (torsion : ∀ x y, (PT).block x y ^ entry = 1)
    (aUnit : (u.negate divides).val.val.Coprime entry)
    (bUnit : ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val.val.Coprime entry)
    (charge : ℕ) (markCharge : (RT).right_grade mark + charge ≡ 0 [MOD (RT).rightOrder])
    (difference : (u.negate divides).val.val + charge ≡
      ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val.val [MOD period])
    (live : ∃ y, (PT).rightFields.get mark y ≠ 0)
    (unitOnSupport : ∀ y, (PT).rightFields.get mark y ≠ 0 → ‖embed ((PT).rightFields.get mark y)‖ = 1)
    (finiteR : (ResidueBoundaryGadget.rays RT (operatorContour rightControl rightControl)).Finite)
    (finiteL : (ResidueBoundaryGadget.rays RT (fun _ : Fin 2 => false)).Finite)
    [Fintype (FieldReaderClass (rightRequestedRows conj ((PT).rightFields.get mark) (u.negate divides).val
      ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val))]
    (returnFinite :
      (ResidueBoundaryGadget.rays RT (operatorContour host host)).Finite ∨
      Subsingleton (FieldReaderClass (rightRequestedRows conj ((PT).rightFields.get mark) (u.negate divides).val
        ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val))) :
    ∃ (y : DR.Label) (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
      (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K),
      (∀ u' x z, embed (ρ x z) = (κ * (E.rowFieldLetter y u').packet.cut.chartᴴ) x z) ∧
      (∀ x z, ρ x z = ∑ p : Fin q × Fin q, if z = pinsR p then rightRequestedRows conj ((PT).rightFields.get mark)
        (u.negate divides).val ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val x p
        else 0) ∧
      (∀ j i : Fin q, κ j ᵥ* passageBlock (packetPassage (E.rowFieldLetter y u).packet false).operator j i =
        if i = j then κ i else 0) ∧
      (∀ v w : Fin q, rightRatioBlock (leftPowerSourceMatrix embed u.val.val)
          (leftPowerSourceMatrix embed (nativeSourceOne (phasePeriod := phasePeriod) C.large).val.val) v w * κ =
        κ * passageBlock (packetPassage (E.rowFieldLetter y u).packet true).operator v w) ∧
      ∃ (fv : Fin T.split.blockCount → ℂ)
        (_ : (NativePacketCut.empty D.residuePalette embed).PaidMap (E.rowFieldLetter y u).packet.cut
          (Matrix.of fun z (_ : Unit) => fv z)) (c : ℂ), c ≠ 0 ∧
        ∀ x, κ x ⬝ᵥ fv = c * embed ((PT).rightFields.get mark x) := by
  let rows := rightRequestedRows conj ((PT).rightFields.get mark) (u.negate divides).val
    ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val
  let _ : Fintype (FieldReaderClass rows) := ‹Fintype (FieldReaderClass (rightRequestedRows conj
    ((PT).rightFields.get mark) (u.negate divides).val ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate
      divides).val))›
  let mass := Finset.card (Finset.filter (fun j : Fin q => (PT).rightFields.get mark j ≠ 0) Finset.univ)
  have keeps := D.transpose.selectedField_keeps leftControlT rightControlT sourcesT a b _ _ aSource bSource conj mirror
    mark order entryPositive periodPositive entryDivides leftDivides rightDivides compatible edge left right hadamard
    torsion aUnit bUnit charge markCharge difference live unitOnSupport finiteR finiteL returnFinite
  obtain ⟨grade, read, chart, cut, Lp, -, -, -, leftRead, -, ratios⟩ :=
    exists_placedSelectedFieldLeftPassage_withRatios leftControlT conj mirror mark (u.negate divides).val
      ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val order entryPositive
      periodPositive entryDivides leftDivides rightDivides compatible edge left right hadamard torsion aUnit bUnit
      charge markCharge difference live unitOnSupport finiteR finiteL
  have massPositive : 0 < mass := by
    obtain ⟨i, hi⟩ := live
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let A : Matrix (Fin q) (Fin q) (PT).field.K := Matrix.of fun x y => (PT).block x y ^ (u.negate divides).val.val
  let B : Matrix (Fin q) (Fin q) (PT).field.K :=
    Matrix.of fun x y => (PT).block x y ^ ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate
        divides).val.val
  let f := (PT).rightFields.get mark
  let _ : Fintype (FieldReaderClass (fieldCurrentHost conj A B f)) := ‹Fintype (FieldReaderClass rows)›
  let _ : Fintype (FieldReaderClass (fieldCurrentHost (P := D.presentation) conj A B f)) :=
    ‹Fintype (FieldReaderClass rows)›
  have aRead : (sourcesT a).matrix = A.map embed := aSource
  have bRead : (sourcesT b).matrix = B.map embed := bSource
  have hA : (A.map embed).IsHadamard := aRead ▸ (sourcesT a).hadamard
  have hB : (B.map embed).IsHadamard := bRead ▸ (sourcesT b).hadamard
  have qLive : (q : D.presentation.field.K) ≠ 0 :=
    (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr order.ne')
  have norm := fieldSupport_mass embed f unitOnSupport
  obtain ⟨y, contained⟩ := D.exists_rowFieldBankLabel DR _ mirror conj compatible edge left right A B f
    (q : (PT).field.K) read qLive order massPositive hA hB norm
  let V := fieldRangeInclusion embedT rows mass
  let K := fieldClassInclusion chart embedT
  let bankR := T.carriedAtomProbeChart y.selected.representative DR.root
  have containedT : bankR * bankRᴴ * V = V := contained
  have vIso : Vᴴ * V = 1 := fieldRangeInclusion_isometry chart embedT massPositive compatible
  have kIso : Kᴴ * K = 1 := fieldClassInclusion_isometry chart embedT compatible
  let Dm := mixedProbePassage (checkerboardSourceCrossing ((C.source DL.control u).mirrorSource DL.control).matrix)
    (checkerboardSourceCrossing ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix)
  have hcu : checkerboardSourceCrossing ((C.source DL.control u).mirrorSource DL.control).matrix =
      checkerboardSourceCrossing (sourcesT a).matrix := by
    rw [aSource]
    exact mirrorSourceCrossing D divides torsionP hadamardP DL.control (C.source DL.control u) u rfl
  have hc1 : checkerboardSourceCrossing
      ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control).matrix =
      checkerboardSourceCrossing (sourcesT b).matrix := by
    rw [bSource]
    exact mirrorSourceCrossing D divides torsionP hadamardP DL.control (C.source DL.control (nativeSourceOne C.large))
      (nativeSourceOne C.large) rfl
  have dmEq : Dm = mixedProbePassage (checkerboardSourceCrossing (sourcesT a).matrix)
      (checkerboardSourceCrossing (sourcesT b).matrix) := by
    simp only [Dm, hcu, hc1]
  have aReadT : (sourcesT a).matrix = A.map embedT := aSource
  have bReadT : (sourcesT b).matrix = B.map embedT := bSource
  have dmEqT : Dm = mixedProbePassage (checkerboardSourceCrossing (A.map embedT))
      (checkerboardSourceCrossing (B.map embedT)) := by
    rw [dmEq, aReadT, bReadT]
  have vSlide : ∀ j i, passageBlock Dm j i * V = V * passageBlock (restrictProbePassage V Dm) j i := by
    intro j i
    rw [dmEq]
    exact restrictProbePassage_block_slide V vIso _ (fun j i v => keeps j i v) j i
  have copied : ∀ j i, passageBlock (restrictProbePassage V Dm) j i *ᵥ Kᴴ.col i =
      if j = i then Kᴴ.col i else 0 := by
    intro j i
    have column : Kᴴ.col i = (star ((Real.sqrt (chart.width : ℝ) : ℂ)⁻¹ *
        embedT (fieldReaderPhase conj rows mass i))) •
        (fun c : FieldReaderClass rows => if c = fieldReaderClass rows i then (1 : ℂ) else 0) := by
      funext c
      simp only [K, fieldClassInclusion, classDecoder, Matrix.col_apply, Matrix.conjTranspose_apply, Pi.smul_apply,
        smul_eq_mul]
      split_ifs with h1 h2 h2
      · rw [mul_one]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rw [star_zero, mul_zero]
    have copy : passageBlock (restrictProbePassage V (mixedProbePassage (checkerboardSourceCrossing (A.map embedT))
        (checkerboardSourceCrossing (B.map embedT)))) j i *ᵥ
          (fun c : FieldReaderClass rows => if c = fieldReaderClass rows i then (1 : ℂ) else 0) =
        if j = i then (fun c : FieldReaderClass rows => if c = fieldReaderClass rows i then (1 : ℂ) else 0) else 0 :=
      fieldRangeRightPassage_copiedColumn conj A B f chart compatible order massPositive hA hB i j
    rw [column, Matrix.mulVec_smul, dmEqT, copy]
    split_ifs <;> simp
  have own := E.rowFieldReading_own (E.rowFieldLetter y u) K V containedT vSlide copied
  let Lcyc := leftChargedCycleMatrix (P := PT) embedT (u.negate divides).val
    ((nativeSourceOne (phasePeriod := phasePeriod) C.large).negate divides).val
  have fBlocks : CheckerboardBlockProjections (restrictProbePassage K ((q : ℂ)⁻¹ • Lcyc)) := by
    have b := Lp.blocks
    rw [leftRead] at b
    exact b
  have letterOwn : CheckerboardBlockProjections (checkerboardCurrentOppositePassage (Real.sqrt (q : ℝ) : ℂ) bankR) := by
    have b := (E.rowFieldLetter y u).packet.right.blocks
    rw [(E.rowFieldLetter y u).own, Fintype.card_fin] at b
    exact b
  have sSlide := fieldEnvelope_ownSlide embedT conj compatible A B f massPositive chart bankR letterOwn containedT Lcyc
    (fun z x => leftChargedCycleMatrix_block (P := PT) embedT _ _ x z) fBlocks
  have kSlide := fieldClass_rightRatioSlide divides torsionP hadamardP u (nativeSourceOne C.large) K kIso ratios
  let s := (Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ)
  let st := E.rowFieldState y u (u.negate divides).val ((nativeSourceOne C.large).negate divides).val periodPositive
    leftDivides rightDivides mark grade mirror conj compatible edge left right chart massPositive read hA hB containedT
  let c' : ℂ := (q : ℂ) * ((Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ)) /
    ((E.rowFieldLetter y u).packet.cut.gauge : ℂ)
  have wLive : (Real.sqrt (chart.width : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr chart.width_pos)).ne'
  have mLive : (Real.sqrt (mass : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr massPositive)).ne'
  have qLiveC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr order.ne'
  have gLive : ((E.rowFieldLetter y u).packet.cut.gauge : ℂ) ≠ 0 := (E.rowFieldLetter y u).packet.cut.gauge.ne_zero
  refine ⟨y, s • (K * (bankRᴴ * V)ᴴ), fun x z => ∑ p : Fin q × Fin q, if z = pinsR p then rows x p else 0,
    fun u' x z => ?_, fun _ _ => rfl, fun j i => ?_, fun v w => ?_, _, st, s * c', ?_, fun x => ?_⟩
  · refine Eq.trans (rowField_read chart massPositive bankR containedT x z) ?_
    rw [(E.rowFieldLetter y u').chart]
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rfl
  · show (s • (K * (bankRᴴ * V)ᴴ) j) ᵥ* _ = if i = j then s • (K * (bankRᴴ * V)ᴴ) i else 0
    rw [Matrix.smul_vecMul, own j i]
    split_ifs
    · rfl
    · exact smul_zero _
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact E.rowFieldReading_slide (E.rowFieldLetter y u) K V _ fBlocks _ (fun z x => by
      have h := sSlide z x
      simp only [Fintype.card_fin]
      exact h) kSlide v w
  · exact mul_ne_zero (mul_ne_zero wLive mLive) (div_ne_zero (mul_ne_zero qLiveC (mul_ne_zero mLive wLive)) gLive)
  · have h := congrFun (rowFieldVector_reading y conj compatible mark (u.negate divides).val
      ((nativeSourceOne C.large).negate divides).val chart massPositive hA hB containedT) x
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at h
    simp only [dotProduct, Matrix.smul_apply, smul_eq_mul]
    change _ = s * c' * embedT ((PT).rightFields.get mark x)
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [c']
    ring

end EvenTableLetters

end SymPlGH.Record.Direct
