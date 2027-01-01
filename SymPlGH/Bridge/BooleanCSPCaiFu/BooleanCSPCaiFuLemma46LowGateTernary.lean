module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSelectedPortDiagonal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46TernaryHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePairSquareResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightDiagonalPower

/-!
# Ternary fourth-root charts with named left parity

The middle zero cap and three-copy chain invert one normalized
fourth-root coefficient. Dressing the first port and merging the
two surrounding ports gives the exact non-fourth-root diagonal.
The original vacuum appears to the fourth power.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsCFGWBinaryAffine)

/-- Three serial copies of a scaled right diagonal retain the cube
of its scale and of its selected ratio. -/
theorem caiFuRightDiagonalCube_value
    (P : Presentation 2)
    (diagonal : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (hwire : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (scale ratio : P.K)
    (hdiagonal : ∀ x y : Fin 2, diagonal.sourceValue ![x,y] =
      if x = y then scale * (if x = 0 then 1 else ratio) else 0)
    (x y : Fin 2) :
    (caiFuRightDiagonalPowerBoundary P diagonal wire [(), ()]).sourceValue ![x,y] =
      if x = y then scale ^ 3 * (if x = 0 then 1 else ratio ^ 3) else 0 := by
  rw [caiFuRightDiagonalPowerBoundary_value P diagonal wire
    (fun x => scale * (if x = 0 then 1 else ratio)) 1 hdiagonal hwire [(), ()]]
  by_cases same : x = y
  · subst y
    by_cases zero : x = 0 <;> simp [caiFuRightDiagonalPowerEntry, zero] <;> ring
  · simp [same]

/-- The full even ternary chart of Lemma 4.6 gives an actual diagonal
in the original palette with a nonzero ratio outside the fourth roots.
Only the named left zero and parity gates and right EQ₂ are needed. -/
theorem caiFuActualEvenTernary_diagonal_of_twoFree
    (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (dimension : chart.dimension = 2)
    (roots : ∀ word, source.sourceValue word ≠ 0 →
      (source.sourceValue word / source.sourceValue (fun _ => 0)) ^ 4 = 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source))
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0) :
    ∃ (diagonal : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false)) (scale ratio : P.K),
      scale ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      ∀ x y : Fin 2, diagonal.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0 := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have full := caiFuActualEvenFull_of_chart_card P 3 source chart even (by rw [dimension]; decide)
  let scale := source.sourceValue (fun _ => 0)
  let a := source.sourceValue ![0,1,1] / scale
  let b := source.sourceValue ![1,0,1] / scale
  let c := source.sourceValue ![1,1,0] / scale
  have scaleNZ : scale ≠ 0 := (full _).mpr (by decide)
  have hA : a ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have hB : b ^ 4 = 1 := roots _ ((full _).mpr (by decide))
  have square : c ^ 2 = -((a * b) ^ 2) :=
    caiFuEvenTernary_defectiveCrossSquare P source full roots outside
  have vac : source.sourceValue ![0,0,0] = scale := congrArg source.sourceValue (by decide)
  have valueA : source.sourceValue ![0,1,1] = scale * a := by
    dsimp only [a]
    rw [mul_comm, div_mul_cancel₀ _ scaleNZ]
  have valueB : source.sourceValue ![1,0,1] = scale * b := by
    dsimp only [b]
    rw [mul_comm, div_mul_cancel₀ _ scaleNZ]
  have valueC : source.sourceValue ![1,1,0] = scale * c := by
    dsimp only [c]
    rw [mul_comm, div_mul_cancel₀ _ scaleNZ]
  have leftWire (x y : Fin 2) : binary.boundary.sourceValue ![x,y] = if x = y then 1 else 0 := by
    simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
  have parity (output x y : Fin 2) : ternary.boundary.sourceValue ![output,x,y] =
      if (x.val + y.val + output.val) % 2 = 0 then 1 else 0 := by
    rw [ternary.actual_ternary_table]
    fin_cases output <;> fin_cases x <;> fin_cases y <;>
      simp [caiFuEvenParitySignature, booleanHammingWeight, Fin.sum_univ_three]
  let middle := caiFuLemma46MiddleZeroCap source pin.boundary
  have readMiddle (x y : Fin 2) : middle.sourceValue ![x,y] =
      if x = y then scale * (if x = 0 then 1 else b) else 0 := by
    dsimp only [middle]
    rw [caiFuLemma46MiddleZeroCap_value source pin.boundary pin.boundary_table]
    fin_cases x <;> fin_cases y <;>
      simp [vac, valueB, even ![1,0,0] (by decide), even ![0,0,1] (by decide)]
  let cube := caiFuRightDiagonalPowerBoundary P middle binary.boundary [(), ()]
  let caps := binary.actualEqualityCaps wire wireValue
  let dressed := caiFuActualRightDiagonalAt caps 2 0 source cube
  have readDressed (word : Fin 3 → Fin 2) : dressed.sourceValue word =
      scale ^ 3 * (if word 0 = 0 then 1 else b ^ 3) * source.sourceValue word :=
    caiFuActualRightDiagonalAt_scaledValue caps 2 0 source cube (scale ^ 3) (b ^ 3)
      (caiFuRightDiagonalCube_value P middle binary.boundary leftWire scale b readMiddle) word
  let diagonal := caiFuActualAdjacentParityMergeRightBoundary 1 (by decide) 1
    dressed ternary.boundary wire
  let ratio := (a + c * b ^ 3) / 2
  have twice : (2 : P.K) * ratio = a + c * b ^ 3 := by
    dsimp only [ratio]
    rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
  refine ⟨diagonal, 2 * scale ^ 4, ratio, mul_ne_zero (by norm_num) (pow_ne_zero _ scaleNZ),
    caiFuLemma46_defectiveRatio_nonzero P a b c hA hB square,
    caiFuLemma46_defectiveRatio_notFourthRoot a b c hA hB square, fun x y => ?_⟩
  have pair : (![x,y] : Fin 2 → Fin 2) = Fin.cons x (fun _ : Fin 1 => y) := by
    funext i
    fin_cases i <;> rfl
  have first : ∀ x y : Fin 2,
      rotateAssignmentN 1 (Fin.cons 0 (Fin.cons x (fun _ : Fin 1 => y))) = ![x,y,0] := by decide
  have last : ∀ x y : Fin 2,
      rotateAssignmentN 1 (Fin.cons 1 (Fin.cons (1 + x) (fun _ : Fin 1 => y))) =
        ![1 + x,y,1] := by decide
  have invert : b ^ 3 * b = 1 := by rw [← pow_succ]; exact hB
  have report : (2 * scale ^ 4) * ratio = scale ^ 4 * (a + c * b ^ 3) := by
    rw [mul_comm 2, mul_assoc, twice]
  dsimp only [diagonal]
  rw [pair, caiFuActualAdjacentParityMergeRightBoundary_xor 1 (by decide) 1
    dressed ternary.boundary parity wire wireValue, first, last, readDressed, readDressed, report]
  fin_cases x <;> fin_cases y <;>
    simp [vac, valueA, valueB, valueC, show (1 + 0 : Fin 2) = 1 by decide,
      show (1 + 1 : Fin 2) = 0 by decide, even ![0,0,1] (by decide), even ![0,1,0] (by decide),
      even ![1,0,0] (by decide), even ![1,1,1] (by decide)]
  · calc
      _ = scale ^ 4 * (1 + b ^ 3 * b) := by ring
      _ = _ := by rw [invert]; ring
  · ring

end SymPlGH.Bridge
