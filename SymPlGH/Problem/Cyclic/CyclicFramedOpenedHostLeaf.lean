module

public import SymPlGH.Problem.Cyclic.CyclicFramedHostCoupons
public import SymPlGH.Problem.SingletonSquareOpenedHost
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicNeutralUnits

/-!
# The actual open host inclusions on both shores

The left inclusion is the coordinate projection. The right
inclusion uses one original edge and the complementary bundle,
with the exact reciprocal colour count in its normalized matrix.
Each leaf exposes its live class port before any selection is read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "one[" a "]" => (fun _ : Fin 1 => a)

abbrev Left_cyclicFramedOpenedHostLeaf := (Nat.gcd_dvd_left D.leftFramedOrder entry).trans C.leftDivides
abbrev Right_cyclicFramedOpenedHostLeaf := (Nat.gcd_dvd_left D.rightFramedOrder entry).trans C.rightDivides
abbrev localLeftUnit := checkerboardCyclicNeutralLeftUnit Local C.tagPeriod C.tag_period_positive (Left_cyclicFramedOpenedHostLeaf C) (Right_cyclicFramedOpenedHostLeaf C)
abbrev localRightUnit := checkerboardCyclicNeutralRightUnit Local C.tagPeriod C.tag_period_positive (Left_cyclicFramedOpenedHostLeaf C) (Right_cyclicFramedOpenedHostLeaf C)
abbrev UnitScale := (((q : D.presentation.field.K)^2)^2)

private theorem unchangedBlock (i j : Fin q) :
    D.presentation.block i j = (1 : D.presentation.field.K) * (RingHom.id _) (D.presentation.block i j) :=
  (one_mul _).symm

private theorem localLeftUnit_read (positive : 0 < q) (x z : Fin q ⊕ Fin q) :
    (localLeftUnit C).table one[x] one[z] = if z = x ∧ shoreSide x = false then UnitScale (D := D) else 0 := by
  have read := checkerboardCyclicNeutralLeftUnit_table Local C.tagPeriod C.tag_period_positive (Left_cyclicFramedOpenedHostLeaf C) (Right_cyclicFramedOpenedHostLeaf C)
    (RingHom.id _) (1 : D.presentation.field.K) unchangedBlock C.tagPeriod_block_pow (C.local_isHadamard positive) x z
  simpa only [checkerboardCyclicNeutralUnitScale,checkerboardCyclicFaceCapScale,one_pow,mul_one] using read

private theorem localRightUnit_read (positive : 0 < q) (x z : Fin q ⊕ Fin q) :
    (localRightUnit C).table one[x] one[z] = if z = x ∧ shoreSide x = true then UnitScale (D := D) else 0 := by
  have read := checkerboardCyclicNeutralRightUnit_table Local C.tagPeriod C.tag_period_positive (Left_cyclicFramedOpenedHostLeaf C) (Right_cyclicFramedOpenedHostLeaf C)
    (RingHom.id _) (1 : D.presentation.field.K) unchangedBlock C.tagPeriod_block_pow (C.local_isHadamard positive) x z
  simpa only [checkerboardCyclicNeutralUnitScale,checkerboardCyclicFaceCapScale,one_pow,mul_one] using read

abbrev CyclicFramedOpenedHostLeaf.rightDual := checkerboardCyclicDual Local C.tagPeriod C.tag_period_positive (Left_cyclicFramedOpenedHostLeaf C) (Right_cyclicFramedOpenedHostLeaf C)
open CyclicFramedOpenedHostLeaf

/-- The physical host rails carry currents `1` and `-1` in that
order, followed by the neutral readable class position. -/
def openedHostLeaf (side : Bool) : MarkedRectangularOperator Local one[side]
    (Fin.append (Fin.append one[false] one[false]) one[side]) 0
    (Fin.append (Fin.append one[1] one[-1]) 0) := match side with
  | false => openedSingletonHostLeaf (localLeftUnit C) C.hostThrough C.hostThrough.turnCheckerboardWire
  | true => openedSingletonHostLeaf (localRightUnit C) (checkerboardCyclicPrimal Local) (rightDual C)

/-- Normalized rank-one host matrices in their original row and
column coordinates. The complementary bundle supplies the dual. -/
def hostMatrix (side : Bool) (x : Fin q) : Matrix (Fin q) (Fin q) D.presentation.field.K :=
  Matrix.of fun a b => if side then (q : D.presentation.field.K)⁻¹ *
    (D.presentation.block a x * D.presentation.block b x ^ (C.tagPeriod-1))
    else if a = x ∧ b = x then 1 else 0

/-- The exact multiplicative factor of a physical opened leaf. -/
def openedHostLeafScale (side : Bool) : D.presentation.field.K :=
  (UnitScale (D := D))^5 * if side then (q : D.presentation.field.K) else ((q : D.presentation.field.K)^2)^2

/-- The opened host leaf scale is nonzero. -/
theorem openedHostLeafScale_ne_zero (positive : 0 < q) (side : Bool) :
    openedHostLeafScale (D := D) side ≠ 0 := by
  let _ : CharZero D.presentation.field.K := D.presentation.field.intoQbar.charZero
  have qLive : (q : D.presentation.field.K) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  unfold openedHostLeafScale UnitScale
  apply mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ qLive)))
  cases side
  · exact pow_ne_zero _ (pow_ne_zero _ qLive)
  · exact qLive

/-- The actual open leaf, restricted to one class coordinate, is
zero unless that coordinate agrees with the original source colour. -/
theorem openedHostLeaf_table (positive : 0 < q) (side : Bool) (a b label x : Fin q) :
    (C.openedHostLeaf side).table
      (Fin.append (Fin.append one[Sum.inl a] one[Sum.inl b]) (decoderOutput side label)) (decoderOutput side x) =
      if label = x then openedHostLeafScale (D := D) side * C.hostMatrix side x a b else 0 := by
  cases side
  · change (openedSingletonHostLeaf (localLeftUnit C) C.hostThrough C.hostThrough.turnCheckerboardWire).table
      (Fin.append (Fin.append (decoderOutput false a) (decoderOutput false b)) (decoderOutput false label))
      (decoderOutput false x) = _
    rw [table_openedSingletonHostLeaf _ _ _ (UnitScale (D := D)) (C.localLeftUnit_read positive)]
    have primal : C.hostThrough.table (decoderOutput false a) (decoderOutput false x) =
        if a = x then (q : D.presentation.field.K)^2 else 0 := C.hostThrough_table positive a x
    have dual : C.hostThrough.turnCheckerboardWire.table (decoderOutput false b) (decoderOutput false x) =
        if x = b then (q : D.presentation.field.K)^2 else 0 :=
      (C.hostThrough.table_turnCheckerboardWire _ _).trans (C.hostThrough_table positive x b)
    rw [primal,dual]
    by_cases tag : label = x <;> by_cases first : a = x <;> by_cases last : b = x <;>
      simp [tag,first,last,Ne.symm,openedHostLeafScale,hostMatrix,pow_two,mul_assoc]
  · change (openedSingletonHostLeaf (localRightUnit C) (checkerboardCyclicPrimal Local) (rightDual C)).table
      (Fin.append (Fin.append (decoderOutput false a) (decoderOutput false b)) (decoderOutput true label))
      (decoderOutput true x) = _
    rw [table_openedSingletonHostLeaf _ _ _ (UnitScale (D := D)) (C.localRightUnit_read positive)]
    have primal : (checkerboardCyclicPrimal Local).table (decoderOutput false a) (decoderOutput true x) =
        D.presentation.block a x := checkerboardCyclicPrimal_table Local a x
    have dual : (rightDual C).table (decoderOutput false b) (decoderOutput true x) =
        D.presentation.block b x ^ (C.tagPeriod-1) :=
      checkerboardCyclicDual_table Local C.tagPeriod C.tag_period_positive (Left_cyclicFramedOpenedHostLeaf C) (Right_cyclicFramedOpenedHostLeaf C) b x
    rw [primal,dual]
    let _ : CharZero D.presentation.field.K := D.presentation.field.intoQbar.charZero
    have qLive : (q : D.presentation.field.K) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
    by_cases tag : label = x
    · simp only [tag,ite_true,openedHostLeafScale,hostMatrix,Matrix.of_apply]
      rw [mul_assoc,← mul_assoc (q : D.presentation.field.K),mul_inv_cancel₀ qLive,one_mul]
    · simp [tag]

end SymPlGH.TwoSorted.FramedCyclicPresentation
