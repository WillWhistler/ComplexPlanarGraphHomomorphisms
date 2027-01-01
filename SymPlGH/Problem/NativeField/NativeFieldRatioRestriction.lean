module

public import SymPlGH.Problem.Native.NativeMixedFieldRatioDiamond
public import SymPlGH.Problem.Mixed.MixedPowerDiamondTable
public import SymPlGH.Problem.Native.NativeFRTFieldRatio
public import SymPlGH.Problem.NativeField.NativeFieldRatioWitness
public import SymPlGH.Core.PoweredRatioRestriction

/-!
# The original field range under the mixed left passage

The marked diamond puts the two original source powers around
the charged projection. Its calibrated value decides whether
an original rank-one ratio is wholly in the occupied range.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition Matrix
open SymPlGH.TwoSorted.ResidueBoundaryGadget (mixedPowerDiamondArmValue)
open scoped Classical Matrix BigOperators

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (G : MarkedRectangularOperator R rightControl rightControl p p)
  (a b : Fin period)

local notation "embed" => P.field.complexEmbedding
local notation "A" => leftPowerSourceMatrix embed a.val
local notation "B" => leftPowerSourceMatrix embed b.val

private theorem complementArm (torsion : ∀ i j, P.block i j ^ period = 1) (k : Fin period)
    (hunit : (leftPowerSourceMatrix embed k.val).IsHadamard) (x y : Fin q) :
    embed (P.block x y ^ (period - k.val)) = star (embed (P.block x y ^ k.val)) := by
  have unit : star (embed (P.block x y ^ k.val)) * embed (P.block x y ^ k.val) = 1 :=
    Unitary.star_mul_self_of_mem (hunit.apply_mem x y)
  have live : embed (P.block x y ^ k.val) ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at unit
    exact zero_ne_one unit
  apply mul_right_cancel₀ live
  rw [← map_mul,← pow_add,Nat.sub_add_cancel k.isLt.le,torsion,map_one,unit]

/-- The two actual opposite arm bundles read the projection's
quadratic form on the exact original mixed ratio. -/
theorem mixedFieldRatioDiamond_table
    {X : Type} [Fintype X] (J : Matrix (Fin q) X ℂ)
    (positive : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (charge : (p 0).2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))
    (torsion : ∀ i j, P.block i j ^ period = 1) (hA : (A).IsHadamard) (hB : (B).IsHadamard)
    (scale : ℝ) (read : (G.table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed =
      (scale : ℂ) • (J * Jᴴ)) (x z : Fin q) :
    let v := poweredLeftRatio A B x z
    embed ((mixedFieldRatioDiamond G a b positive rightDivides charge).table x z) =
      (scale : ℂ) * (star v ⬝ᵥ ((J * Jᴴ) *ᵥ v)) := by
  intro v
  unfold mixedFieldRatioDiamond
  rw [ResidueBoundaryGadget.mixedPowerRightChord_table]
  have pins (y t : Fin q) : operatorContour (controlPins y) (controlPins t) =
      (![Sum.inr y,Sum.inr t] : Fin 2 → Fin q ⊕ Fin q) := by
    funext i
    fin_cases i <;> rfl
  have chord (y t : Fin q) : embed (G.gadget.tensor ![Sum.inr y,Sum.inr t]) =
      (scale : ℂ) * (J * Jᴴ) t y := by
    rw [← pins]
    exact congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M t y) read
  have arms (y t : Fin q) : embed (mixedPowerDiamondArmValue (P := P) (mixedFieldRatioCopies a b) x z y t) =
      v y * star (v t) := by
    change embed (P.block x y ^ (period - a.val) * P.block x t ^ a.val *
      P.block z y ^ b.val * P.block z t ^ (period - b.val)) = _
    simp only [map_mul]
    rw [complementArm torsion a hA,complementArm torsion b hB]
    simp only [v,poweredLeftRatio,leftPowerSourceMatrix,leftPowerRows,Matrix.of_apply,star_mul,star_star]
    ring
  simp only [map_sum,map_mul,chord,arms,dotProduct, Matrix.mulVec,Finset.mul_sum,Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

/-- The literal marked Gram and its calibrated diamond resolve
all original ratios in the occupied field chart. -/
theorem nativeFieldRatioSupport_of_frt
    (conj : P.field.K →+* P.field.K) (mark : Fin P.rightFields.length) {mass : ℕ}
    (chart : FieldReaderClassChart conj (mixedRows conj mark a b) mass)
    [Fintype (FieldReaderClass (mixedRows conj mark a b))]
    (compatible : ∀ y, embed (conj y) = star (embed y)) (order : 0 < q)
    (positive : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (charge : (p 0).2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))
    (torsion : ∀ i j, P.block i j ^ period = 1) (hA : (A).IsHadamard) (hB : (B).IsHadamard)
    (live : ∃ y, P.rightFields.get mark y ≠ 0) (scale : ℝ) (scalePositive : 0 < scale)
    (read : let J := fieldClassInclusion chart embed
      (G.table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed = (scale : ℂ) • (J * Jᴴ))
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    let J := fieldClassInclusion chart embed
    ∀ x z, let v := poweredLeftRatio A B x z
      (J * Jᴴ) *ᵥ v = v ∨ (J * Jᴴ) *ᵥ v = 0 := by
  intro J
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  have kept := exists_fieldClassInclusion_retainedRatio embed conj mark a b chart compatible order hA hB live
  have test := mixedFieldRatioDiamond_table G a b J positive rightDivides charge torsion hA hB scale read
  exact fieldRatioSupport_of_placedDiamond (mixedFieldRatioDiamond G a b positive rightDivides charge)
    J (fieldClassInclusion_isometry chart embed compatible) A B hA hB order scale scalePositive test kept finite

/-- The mixed left-probe passage on the occupied original field
chart has the two COPY resolutions and the prescribed full action. -/
theorem nativeFieldLeftPassage_of_frt
    (conj : P.field.K →+* P.field.K) (mark : Fin P.rightFields.length) {mass : ℕ}
    (chart : FieldReaderClassChart conj (mixedRows conj mark a b) mass)
    [Fintype (FieldReaderClass (mixedRows conj mark a b))]
    (compatible : ∀ y, embed (conj y) = star (embed y)) (order : 0 < q)
    (positive : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (charge : (p 0).2 = (b.val : ZMod R.rightOrder) - (a.val : ZMod R.rightOrder))
    (torsion : ∀ i j, P.block i j ^ period = 1) (hA : (A).IsHadamard) (hB : (B).IsHadamard)
    (live : ∃ y, P.rightFields.get mark y ≠ 0) (scale : ℝ) (scalePositive : 0 < scale)
    (read : let J := fieldClassInclusion chart embed
      (G.table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed = (scale : ℂ) • (J * Jᴴ))
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    let J := fieldClassInclusion chart embed
    let V := (q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b
    let U := restrictProbePassage J V
    CheckerboardBlockProjections U ∧ ∀ z x, passageBlock V z x * J = J * passageBlock U z x := by
  intro J V U
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  have range := nativeFieldRatioSupport_of_frt G a b conj mark chart compatible order positive rightDivides
    charge torsion hA hB live scale scalePositive read finite
  have blocks (z x : Fin q) : passageBlock V z x = (Fintype.card (Fin q) : ℂ)⁻¹ •
      vecMulVec (poweredLeftRatio A B x z) (star (poweredLeftRatio A B x z)) := by
    change (q : ℂ)⁻¹ • passageBlock (leftChargedCycleMatrix embed a b) z x = _
    rw [leftChargedCycleMatrix_block,Fintype.card_fin]
    rfl
  exact powered_left_ratio_restriction hA hB V J (fieldClassInclusion_isometry chart embed compatible) blocks
    (fun z x => range x z)

end SymPlGH.TwoSorted.FieldReaderCycle
