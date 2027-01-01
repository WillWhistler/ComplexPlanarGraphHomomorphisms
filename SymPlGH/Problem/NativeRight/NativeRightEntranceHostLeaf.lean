module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLeaf
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicLeaf

/-!
# The paid right host at one original black angle

The decoded neutral right colour enters a physical COPY with a
primal and a complementary source bundle. Its two exposed left
rails carry the two opposite original currents in host order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {control : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers control period phasePeriod)

local notation "pal" => D.residuePalette
local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "one[" z "]" => (fun _ : Fin 1 => z)

abbrev NativeRightEntranceHostLeaf.primal := checkerboardCyclicPrimal D.residuePalette
open NativeRightEntranceHostLeaf
abbrev NativeRightEntranceHostLeaf.dual := checkerboardCyclicDual D.residuePalette period (Nat.zero_lt_of_lt C.large)
  C.leftDivides C.rightDivides

/-- Place the actual original host leaf at the decoded right colour. -/
def rightEntranceHostLeaf :
    MarkedRectangularOperator pal one[true] (Fin.append one[false] one[false]) 0 (Fin.append one[1] one[-1]) :=
  nativeCheckerboardLeaf control.wire (primal (D := D)) (dual C)

private theorem wireRead (x z : Fin q ⊕ Fin q) :
    control.wire.table one[x] one[z] = if z = x ∧ shoreSide x = true then (control.wireScale : K) else 0 := by
  rcases x with i | i
  · rw [control.wire.table_eq_zero_of_wrong_output]
    · exact (ite_eq_right (fun typed => (Bool.noConfusion typed.2))).symm
    · intro right
      cases right 0
  rcases z with j | j
  · rw [control.wire.table_eq_zero_of_wrong_input]
    · rfl
    · intro right
      cases right 0
  change control.wire.table (singleHostNumbering (rightCarryColour q q) i)
    (singleHostNumbering (rightCarryColour q q) j) = _
  rw [control.readWire]
  by_cases same : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left ⟨rfl,rfl⟩]
  · rw [ite_eq_right same,ite_eq_right (fun hit => same (Sum.inr.inj hit.1).symm)]

/-- The two signed output rails give the literal rank-one table
without adjoining a square root to the original coefficient field. -/
theorem rightEntranceHostLeaf_table (i a b : Fin q) :
    (C.rightEntranceHostLeaf).table (Fin.append one[(Sum.inl a : Fin q ⊕ Fin q)] one[Sum.inl b])
      one[Sum.inr i] =
      (control.wireScale : K) * (D.presentation.block a i * D.presentation.block b i^(period-1)) := by
  rw [rightEntranceHostLeaf,table_nativeCheckerboardLeaf _ _ _ _ (wireRead (D := D)) _ _ _ rfl,
    checkerboardCyclicPrimal_table,checkerboardCyclicDual_table]

include C in
/-- The right entrance host leaf scale, the wire scale times `q`, is nonzero. -/
theorem rightEntranceHostLeafScale_ne_zero :
    (control.wireScale : K) * (q : K) ≠ 0 := by
  let _ : CharZero K := D.presentation.field.intoQbar.charZero
  exact mul_ne_zero control.wireScale.ne_zero (Nat.cast_ne_zero.mpr C.positive.ne')

/-- Over the input field this is the usual host inclusion,
with its one exact nonzero field multiplier. -/
theorem rightEntranceHostLeaf_normalized (i a b : Fin q) :
    (C.rightEntranceHostLeaf).table (Fin.append one[(Sum.inl a : Fin q ⊕ Fin q)] one[Sum.inl b])
      one[Sum.inr i] =
      ((control.wireScale : K) * (q : K)) *
        ((q : K)⁻¹ * (D.presentation.block a i * D.presentation.block b i^(period-1))) := by
  rw [rightEntranceHostLeaf_table]
  let _ : CharZero K := D.presentation.field.intoQbar.charZero
  have live : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  rw [← mul_assoc _ _ (D.presentation.block a i * D.presentation.block b i^(period-1)),
    mul_assoc (control.wireScale : K) (q : K) (q : K)⁻¹, mul_inv_cancel₀ live,mul_one]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
