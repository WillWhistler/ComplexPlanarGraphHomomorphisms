module

public import SymPlGH.Even.Direct.JunctionState
public import SymPlGH.Problem.NativeRight.NativeRightTailMateLabel
public import SymPlGH.Problem.Native.NativeGradedRightClassCopy

/-!
# The genuine dual of a carry is the carry of the opposite power

Lemma 14.13: the cup of `V_(s,2r)` restricts to the cup `coev_(W_(s,r)) = Σ_C v_C^r ⊗ v_C^(-r)`, so that
`W_(s,r)^v = W_(s,-r)`; the class vectors at opposite grades are complex conjugates. The genuine
dual of the carry of a label is paid to the carry of its mate (the label of the opposite
power on the reversed path) by the projector of the dual cut: the dual chart is the conjugate of the class chart,
the phases of opposite powers are conjugate, so the two charts agree; the payment carries the square of the chart
length of the classes.

* `NativePacketCut.PaidMap.ofRangeScaled`: a cut inside another cut, the gauge ratio a field element.
* `RightEntranceCarriers.mateDual`: the genuine dual of the carry of the mate of a label, paid to the carry of the
  label with the identity matrix on the classes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open scoped Matrix

/-- **A cut carried into a larger cut, with a gauge ratio in the field** (Theorem 14.1): if
`B B^* A = A` and the ratio of
the gauges is the complex value of a field unit, the placed projector of `A` is a paid map from `A` to `B` with the
matrix `B^* A`, its payment divided by the ratio. -/
def ofRangeScaled (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed u p Y)
    (range : B.chart * B.chartᴴ * A.chart = A.chart) (ratio : P.field.Kˣ)
    (gauge : embed (ratio : P.field.K) = ((B.gauge / A.gauge : ℂˣ) : ℂ)) :
    A.PaidMap B (B.chartᴴ * A.chart) where
  placed := A.projector
  scale := A.projectorScale * ratio⁻¹
  read := by
    rw [A.projectorRead]
    have live : embed (ratio : P.field.K) ≠ 0 := (map_ne_zero embed).mpr ratio.ne_zero
    have mult : A.multiplier B (A.projectorScale * ratio⁻¹) = embed (A.projectorScale : P.field.K) := by
      unfold NativePacketCut.multiplier
      rw [← gauge, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, mul_assoc, inv_mul_cancel₀ live,
        mul_one]
    rw [mult, ← Matrix.mul_assoc, range]

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rightControl period phasePeriod)
  (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => rightControl.conjugate
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "phase" => fieldReaderPhase conj fineRows q

include C in
/-- The currents of the dual of the carry of the mate of a label are those of the carry of the label. -/
theorem mateDual_currents (tag : RightCarryLabel period phasePeriod) :
    (fun j : Fin 1 => -((fun _ : Fin 1 => -((2 * tag.mate.power.val : ℕ) : D.residuePalette.PortCurrent)) j.rev)) =
      (fun _ : Fin 1 => -((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent)) := by
  funext j
  simp only [neg_neg]
  exact RightCarryLabel.mate_currents C.leftDivides C.rightDivides tag

include C in
/-- **The phases at opposite powers are conjugate** (Lemma 14.13): the fine phase is a root of unity
of order dividing the
period. -/
theorem star_phase_pow_mate (tag : RightCarryLabel period phasePeriod) (x : Fin q) :
    (starRingEnd ℂ) (read (phase x)) ^ tag.mate.power.val = read (phase x) ^ tag.power.val := by
  set φ := read (phase x)
  have hφ : φ ^ period = 1 := C.finePhase_pow_period x
  have periodPositive : 0 < period := Nat.zero_lt_of_lt C.large
  have norm : ‖φ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hφ periodPositive.ne'
  have live : φ ≠ 0 := by
    intro h
    rw [h, norm_zero] at norm
    exact zero_ne_one norm
  have conjInv : (starRingEnd ℂ) φ = φ⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm]
    simp
  have k := tag.power.isLt
  have sum : φ ^ tag.power.val * φ ^ ((period - tag.power.val) % period) = 1 := by
    rw [← pow_add]
    by_cases zero : tag.power.val = 0
    · rw [zero, Nat.sub_zero, Nat.mod_self]
      simp
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt periodPositive (Nat.pos_of_ne_zero zero)), Nat.add_sub_cancel' k.le, hφ]
  rw [conjInv, RightCarryLabel.mate_power, inv_pow]
  exact (eq_inv_of_mul_eq_one_left sum).symm

/-- **The dual chart of the mate is the chart of the label** (Lemma 14.13). -/
theorem mateDual_chart (tag : RightCarryLabel period phasePeriod) :
    MarkedRectangularOperator.reverseDualProbeChart (C.cut tag.mate.power).chart = (C.cut tag.power).chart := by
  rw [C.cut_chart, C.cut_chart]
  ext y c
  simp only [MarkedRectangularOperator.reverseDualProbeChart, Matrix.of_apply, Matrix.mul_apply, star_sum,
    star_mul']
  have rev : y ∘ Fin.rev = y := by
    funext i
    rw [Function.comp_apply, Subsingleton.elim (Fin.rev i) i]
  rw [rev]
  refine Finset.sum_congr rfl fun x _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  · simp only [physicalPinChart, Matrix.of_apply]
    split_ifs <;> simp
  · simp only [phasedClassChart, Matrix.of_apply]
    split_ifs
    · rw [star_mul', star_inv₀, show star (balancedCopyScale C.fine.width) = balancedCopyScale C.fine.width from
        Complex.conj_ofReal _, star_pow, Complex.star_def, C.star_phase_pow_mate tag x]
    · simp

/-- **The genuine dual of the carry of the mate, paid to the carry** (Lemma 14.13:
`W_(R,r)^v = W_(R,-r)`): the projector
of the dual cut, with the identity matrix on the classes; the payment carries the square `w` of the chart length. -/
def mateDual (tag : RightCarryLabel period phasePeriod) :
    (C.packetAt leftControl tag.mate).val.cut.dual.PaidMap (C.packetAt leftControl tag).val.cut
      (1 : Matrix (FieldReaderClass fineRows) (FieldReaderClass fineRows) ℂ) := by
  rw [(C.packetAt leftControl tag.mate).property, (C.packetAt leftControl tag).property]
  refine NativePacketCut.PaidMap.onOriginalCurrents (C.mateDual_currents tag) rfl ?_
  let A := (C.cut tag.mate.power).dual.retypeCurrents (C.mateDual_currents tag)
  let B := (C.cut tag.power).retypeCurrents rfl
  have chartA : A.chart = (C.cut tag.power).chart := by
    rw [NativePacketCut.retypeCurrents_chart]
    exact C.mateDual_chart tag
  have chartB : B.chart = (C.cut tag.power).chart := NativePacketCut.retypeCurrents_chart _ _
  have iso := (C.cut tag.power).isometry
  have widthLive : (C.fine.width : D.presentation.field.K) ≠ 0 := by
    have : CharZero D.presentation.field.K := D.presentation.field.charZero
    exact Nat.cast_ne_zero.mpr C.fine.width_pos.ne'
  have gauge : read ((Units.mk0 (C.fine.width : D.presentation.field.K) widthLive : D.presentation.field.Kˣ) :
      D.presentation.field.K) = ((B.gauge / A.gauge : ℂˣ) : ℂ) := by
    have gB : (B.gauge : ℂ) = balancedCopyScale C.fine.width := by
      rw [NativePacketCut.retypeCurrents_gauge]
      rfl
    have gA : (A.gauge : ℂ) = (balancedCopyScale C.fine.width)⁻¹ := by
      rw [NativePacketCut.retypeCurrents_gauge]
      change (((C.cut tag.mate.power).gauge⁻¹ : ℂˣ) : ℂ) = _
      rw [Units.val_inv_eq_inv_val]
      rfl
    rw [Units.val_div_eq_div_val, gB, gA, div_inv_eq_mul, Units.val_mk0, map_natCast]
    change ((C.fine.width : ℕ) : ℂ) = (Real.sqrt (C.fine.width : ℝ) : ℂ) * (Real.sqrt (C.fine.width : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have range : B.chart * B.chartᴴ * A.chart = A.chart := by
    rw [chartA, chartB, Matrix.mul_assoc, iso, Matrix.mul_one]
  refine (NativePacketCut.PaidMap.ofRangeScaled A B range _ gauge).castMatrix ?_
  rw [chartA, chartB, iso]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
