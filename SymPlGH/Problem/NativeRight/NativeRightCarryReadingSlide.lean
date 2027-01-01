module

public import SymPlGH.Core.FusedCarryReadingSlide
public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers
public import SymPlGH.Problem.NativeRight.NativeRightFineOwnPassage
public import SymPlGH.Problem.Native.NativePoweredRatioSupports
public import SymPlGH.Problem.Native.NativePoweredRangePair
public import SymPlGH.Problem.Odd.OddStarHadamard

/-!
# The own passage of a selected carry slides along its left reading

Lemmas 14.13 and 14.21 and Section 14: the passage `h` of `A_R`
through the carry `W` of a source path `a → b` is `(B^* ⊗ I) χ'^W_(ab) (I ⊗ B)`, with `χ'` the mirror
rectangle of Section 14 and `B` proportional to `E J`, `E = H^(∘2)`. Read in the fine class chart `J`
of the selected packet of a carry label of power `k`, with `E = H^(∘2k)`:
`χ'_(vy) (E J) = (E J) h_(vy)` for all colours `v, y` of `A_R`.

* `rightPowerRightMatrix_readingSlide`: the coarse right power passage is the compression of `χ'` by
  the normalized reading `(q w)^(-1/2) E J_c`, which slides because every right ratio lies in the
  range of the reading or is orthogonal to it.
* `RightEntranceCarriers.packetAt_rightSlide`: the own passage of the selected packet, the fused
  passage of the coarse passage and the reverse-end diagonal of the base passage
  (`packetAt_rightRead`), slides along `E J` with `J` its carry chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope Matrix
open scoped Matrix

variable {q period copies : ℕ} {P : Presentation q q}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj copies) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))]

/-- **The coarse right power passage slides along its reading** (Section 13): with
`K = (q w)^(-1/2) H^(∘copies) J`, `χ'_(vy) K = K Q_(vy)` for the mirror rectangle
`χ' = q⁻¹ rightChargedCycleMatrix a b` and `Q = rightPowerRightMatrix chart a b`. -/
theorem rightPowerRightMatrix_readingSlide (compatible : ∀ z, embed (conj z) = star (embed z))
    (qPositive : 0 < q) (a b : Fin period)
    (ratio :
      let J := fieldClassInclusion chart embed
      let K := ((Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)⁻¹) • (leftPowerSourceMatrix embed copies * J)
      PoweredRangeRatioSupports (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) J K)
    (v y : Fin q) :
    let K := ((Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)⁻¹) •
      (leftPowerSourceMatrix embed copies * fieldClassInclusion chart embed)
    passageBlock ((q : ℂ)⁻¹ • rightChargedCycleMatrix embed a b) v y * K =
      K * passageBlock (rightPowerRightMatrix embed conj chart a b) v y := by
  intro K
  let J := fieldClassInclusion chart embed
  let Dm := leftPowerSourceMatrix embed copies
  let s := (Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)
  have massPositive : 0 < (q : ℝ) * (chart.width : ℝ) :=
    mul_pos (Nat.cast_pos.mpr qPositive) (Nat.cast_pos.mpr chart.width_pos)
  have square : s * s = (q : ℂ) * (chart.width : ℂ) := by
    change (Real.sqrt _ : ℂ) * (Real.sqrt _ : ℂ) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt massPositive.le, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
  have real : star s = s := Complex.conj_ofReal _
  obtain ⟨-, kIso, -, -, -, -⟩ := rightPowerSourceMatrix_rangePair embed conj chart compatible qPositive
  let ρ := poweredRightRatio (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) y v
  have slide := vecMulVec_slide_of_support K kIso ρ (ratio.right y v)
  let u := Jᴴ *ᵥ (Dm *ᵥ ρ)
  have uRead : Jᴴ *ᵥ (Dmᴴ *ᵥ ρ) = Jᴴ *ᵥ (Dmᴴ *ᵥ ρ) := rfl
  have back : Kᴴ *ᵥ ρ = s⁻¹ • (Jᴴ *ᵥ (Dmᴴ *ᵥ ρ)) := by
    change ((s⁻¹) • (Dm * J))ᴴ *ᵥ ρ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      star_inv₀, real]
  have compressed : Kᴴ * vecMulVec ρ (star ρ) * K =
      ((q : ℂ) * (chart.width : ℂ))⁻¹ • vecMulVec (Jᴴ *ᵥ (Dmᴴ *ᵥ ρ)) (star (Jᴴ *ᵥ (Dmᴴ *ᵥ ρ))) := by
    have turn : star ρ ᵥ* K = star (Kᴴ *ᵥ ρ) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, turn, back, star_smul, star_inv₀, real, ← square,
      mul_inv]
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    ring
  have chiBlock : passageBlock ((q : ℂ)⁻¹ • rightChargedCycleMatrix embed a b) v y =
      (q : ℂ)⁻¹ • vecMulVec ρ (star ρ) := by
    ext i j
    rfl
  have qBlock := rightPowerRightMatrix_block embed conj chart a b v y
  simp only at qBlock
  rw [chiBlock, Matrix.smul_mul, slide, compressed, qBlock, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  have scalar : (q : ℂ)⁻¹ * ((q : ℂ) * (chart.width : ℂ))⁻¹ = ((q : ℂ) ^ 2 * (chart.width : ℂ))⁻¹ := by
    rw [← mul_inv, ← mul_assoc, ← pow_two]
  rw [scalar]

end SymPlGH.TwoSorted.FieldReaderCycle

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle Matrix
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}

local notation "read" => D.presentation.field.complexEmbedding

variable (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}

local notation "conj" => rightControl.conjugate
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass fineRows

/-- A phase that turns a conjugate row into another one turns the row itself back. -/
private theorem mul_phase_of_conjRow {A B b : ℂ} (row : star A = b * star B) (unit : b * star b = 1) :
    A * b = B := by
  have h : A = star b * B := by
    have := congrArg star row
    rwa [star_star, star_mul, star_star, mul_comm] at this
  rw [h]
  calc star b * B * b = B * (b * star b) := by ring
    _ = B := by rw [unit, mul_one]

namespace RightEntranceCarriers

variable (C : D.RightEntranceCarriers rightControl period phasePeriod)

/-- **The own passage of a selected carry slides along its left reading** (Section 14 and Lemmas 14.13 and 14.21): for
every label of power `k`, with `E = H^(∘2k)` and `J` the carry chart of the label, `χ'_(vy) (E J) = (E J) h_(vy)`,
where `χ' = q⁻¹ rightChargedCycleMatrix a b` is the mirror rectangle of the source path `a → b` of the label
(Section 14) and `h` is the passage of `A_R` through the selected packet. -/
theorem packetAt_rightSlide (tag : RightCarryLabel period phasePeriod) (v y : Fin q) :
    let T := D.rightCarryChartForControl (half := tag.power.val) rightControl C.positive C.hadamard C.fine
      (C.coarse tag.power)
    let Λ := leftPowerSourceMatrix read (2 * tag.power.val) * T.carryChart
    passageBlock ((q : ℂ)⁻¹ • rightChargedCycleMatrix read tag.start.val tag.finish.val) v y * Λ =
      Λ * passageBlock (C.packetAt leftControl tag).val.right.operator v y := by
  intro T Λ
  have e (i j : Fin q) :
      D.presentation.block i j ^ (rightControl.mirror.period-1) = conj (D.presentation.block i j) :=
    (read).injective ((rightControl.edge i j).trans (rightControl.compatible _).symm)
  have eL (m : Fin D.presentation.leftFields.length) (i : Fin q) :
      D.presentation.leftFields.get (rightControl.mirror.leftLabel m) i = conj (D.presentation.leftFields.get m i) :=
    (read).injective ((rightControl.left m i).trans (rightControl.compatible _).symm)
  have eR (m : Fin D.presentation.rightFields.length) (i : Fin q) :
      D.presentation.rightFields.get (rightControl.mirror.rightLabel m) i =
        conj (D.presentation.rightFields.get m i) :=
    (read).injective ((rightControl.right m i).trans (rightControl.compatible _).symm)
  have periodPositive : 0 < period := Nat.zero_lt_of_lt C.large
  have phaseRoots (i j : Fin q) : D.presentation.complexMatrix i j ^ phasePeriod = 1 := by
    change read (D.presentation.block i j) ^ phasePeriod = 1
    rw [← map_pow, C.phaseTorsion, map_one]
  have powers (n : ℕ) (coprime : n.Coprime phasePeriod) : (leftPowerSourceMatrix read n).IsHadamard := by
    have h : leftPowerSourceMatrix read n = Matrix.of fun i j => D.presentation.complexMatrix i j ^ n := by
      ext i j
      exact map_pow read (D.presentation.block i j) n
    rw [h]
    exact hadamard_entrywisePower_of_coprime _ C.hadamard C.positive phasePeriod n C.phasePositive coprime phaseRoots
  have unit (i j : Fin q) : star (read (D.presentation.block i j)) * read (D.presentation.block i j) = 1 :=
    Unitary.star_mul_self_of_mem (C.hadamard.apply_mem i j)
  have rRead : rightControl.wire.table.map read = read rightControl.wireScale •
      (physicalPinChart (controlEmbedding q q) * (physicalPinChart (controlEmbedding q q))ᴴ) :=
    rightControl.table_map_wireProjection
  have highRatio := poweredRangeRatioSupports_of_frt (C.coarse tag.power) tag.start.val.val tag.finish.val.val
    tag.property periodPositive C.positive C.leftDivides C.rightDivides rightControl.compatible C.torsion
    C.phasePositive tag.start.property C.phaseTorsion C.hadamard rightControl.mirror e eL eR C.finiteL C.finiteR
  have baseRatio := poweredRangeRatioSupports_of_frt C.fine C.baseStart.val.val C.baseFinish.val.val C.basePath
    periodPositive C.positive C.leftDivides C.rightDivides rightControl.compatible C.torsion C.phasePositive
    C.baseStart.property C.phaseTorsion C.hadamard rightControl.mirror e eL eR C.finiteL C.finiteR
  obtain ⟨-, -, -, -, -, coarseBlocks, -⟩ := exists_placedMatchedRightPowerPassage read conj (C.coarse tag.power)
    tag.start.val tag.finish.val tag.property C.positive C.leftDivides C.rightDivides C.torsion unit
    (powers _ tag.start.property) (powers _ tag.finish.property) highRatio rightControl.wire rightControl.wireScale
    rightControl.wireScale.ne_zero rRead rightControl.mirror rightControl.compatible e eL eR
  obtain ⟨F, fRead, -⟩ := exists_markedRightFineOwnPassage read conj C.fine C.baseStart.val C.baseFinish.val
    C.basePath C.positive C.leftDivides C.rightDivides C.torsion unit (powers _ C.baseStart.property)
    (powers _ C.baseFinish.property) baseRatio rightControl.wire rightControl.wireScale
    rightControl.wireScale.ne_zero rRead rightControl.mirror rightControl.compatible e eL eR C.finiteTwo
  have revBlocks : CheckerboardBlockProjections F.exchange :=
    checkerboardBlockProjections_of_copyNatural F.exchange F.iso F.coiso F.copyLeft (fun a => by
      ext u b
      simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock] using F.units.first u a b)
  have transparent := passageBlock_rowTransparent_of_units F.exchange F.units revBlocks.hermitian
  have revIso := F.iso
  have revCoiso := F.coiso
  rw [fRead] at transparent revIso revCoiso
  have coarseUnitary := coarseBlocks.unitary
  have pUnitary := successiveCarrierPassage_unitary _ _ coarseUnitary.1 coarseUnitary.2 revIso revCoiso
  have uRead := C.packetAt_rightRead leftControl tag
  have uIso := (C.packetAt leftControl tag).val.right.blocks.unitary.1
  rw [uRead] at uIso
  have coarseSlide := rightPowerRightMatrix_readingSlide read conj (C.coarse tag.power) rightControl.compatible
    C.positive tag.start.val tag.finish.val highRatio
  have fused := rightCarryPassage_reading_slide T.parent (read ∘ T.transition) (fun j => T.transitionUnit j)
    _ _ transparent pUnitary.1 uIso _ _ coarseSlide v y
  rw [← uRead] at fused
  have live (x : Fin q) : D.presentation.block ⟨0, C.positive⟩ x ≠ 0 := by
    intro zero
    have u := unit ⟨0, C.positive⟩ x
    rw [zero, map_zero, mul_zero] at u
    exact zero_ne_one u
  have sameChart : T.coarseChart = fieldClassInclusion (C.coarse tag.power) read :=
    nativeRightCarryChart_coarseChart (half := tag.power.val) C.fine (C.coarse tag.power) ⟨0, C.positive⟩ live
      rightControl.compatible rightControl.mirror e eL eR
  have fineRead (x y : Fin q) :
      leftPowerSourceMatrix read (2 * tag.power.val) x y * (read ∘ T.finePhase) y =
        read (D.presentation.block x (fieldReaderRepresentative fineRows (T.fine y)) ^ (2 * tag.power.val)) := by
    have row := congrArg read (C.fine.row y x)
    have phaseUnit := congrArg read (C.fine.unit y)
    rw [map_mul, rightControl.compatible] at phaseUnit
    rw [map_one] at phaseUnit
    simp only [rightPowerConjugateRows, map_mul, rightControl.compatible] at row
    have base := mul_phase_of_conjRow row phaseUnit
    change read (D.presentation.block x y ^ (2 * tag.power.val)) *
        read (fieldReaderPhase conj fineRows q y ^ tag.power.val) =
      read (D.presentation.block x (fieldReaderRepresentative fineRows (fieldReaderClass fineRows y)) ^
        (2 * tag.power.val))
    rw [pow_mul (D.presentation.block x y), pow_mul (D.presentation.block x _),
        map_pow read (D.presentation.block x y ^ 2),
      map_pow read (fieldReaderPhase conj fineRows q y), map_pow read (D.presentation.block x _ ^ 2), ← mul_pow, base]
  have coarseRead (x y : Fin q) :
      leftPowerSourceMatrix read (2 * tag.power.val) x y * (read ∘ T.coarsePhase) y =
        read (D.presentation.block x (fieldReaderRepresentative
          (rightPowerConjugateRows (P := D.presentation) conj (2 * tag.power.val)) (T.parent (T.fine y))) ^
            (2 * tag.power.val)) := by
    have row := congrArg read ((C.coarse tag.power).row y x)
    have phaseUnit := congrArg read ((C.coarse tag.power).unit y)
    rw [map_mul, rightControl.compatible] at phaseUnit
    rw [map_one] at phaseUnit
    simp only [rightPowerConjugateRows, map_mul, rightControl.compatible] at row
    have base := mul_phase_of_conjRow row phaseUnit
    have label : T.parent (T.fine y) =
        fieldReaderClass (rightPowerConjugateRows (P := D.presentation) conj (2 * tag.power.val)) y :=
      rightCarryParent_fineOf C.fine y
    rw [label]
    exact base
  have chartId := fusedFirstLift_phasedClassCharts T.fine T.parent T.fineWidth T.coarseWidth T.finePositive
    T.fineCount T.coarseCount (read ∘ T.finePhase) (read ∘ T.coarsePhase) (read ∘ T.transition)
    (fun x => by simp only [Function.comp_apply]; rw [T.phaseRead x, map_mul])
    (fun j => T.transitionUnit j) (leftPowerSourceMatrix read (2 * tag.power.val))
    (fun x j => read (D.presentation.block x (fieldReaderRepresentative fineRows j) ^ (2 * tag.power.val)))
    (fun x c => read (D.presentation.block x (fieldReaderRepresentative
      (rightPowerConjugateRows (P := D.presentation) conj (2 * tag.power.val)) c) ^ (2 * tag.power.val)))
    fineRead coarseRead
  let s := (Real.sqrt ((q : ℝ) * ((C.coarse tag.power).width : ℝ)) : ℂ)
  let κ := (balancedCopyScale T.coarseWidth)⁻¹ * T.coarseWidth *
    ((balancedCopyScale T.fineWidth)⁻¹ * T.fineWidth)⁻¹
  have reading : fusedFirstLift (J := Fine) (s⁻¹ • (leftPowerSourceMatrix read (2 * tag.power.val) *
      fieldClassInclusion (C.coarse tag.power) read)) * (rightCarryFusion T.parent (read ∘ T.transition))ᴴ =
        (s⁻¹ * κ) • Λ := by
    rw [fusedFirstLift_smul, Matrix.smul_mul, ← sameChart, chartId, smul_smul]
  rw [reading] at fused
  have massPositive : 0 < (q : ℝ) * ((C.coarse tag.power).width : ℝ) :=
    mul_pos (Nat.cast_pos.mpr C.positive) (Nat.cast_pos.mpr (C.coarse tag.power).width_pos)
  have sLive : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 massPositive).ne'
  have κLive : κ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (balancedCopyScale_ne_zero _ T.coarsePositive))
      (Nat.cast_ne_zero.mpr T.coarsePositive.ne')) (inv_ne_zero (mul_ne_zero
        (inv_ne_zero (balancedCopyScale_ne_zero _ T.finePositive)) (Nat.cast_ne_zero.mpr T.finePositive.ne')))
  exact reading_slide_of_smul _ _ Λ (s⁻¹ * κ) (mul_ne_zero (inv_ne_zero sLive) κLive) fused

end RightEntranceCarriers

end SymPlGH.TwoSorted.FramedProductData
