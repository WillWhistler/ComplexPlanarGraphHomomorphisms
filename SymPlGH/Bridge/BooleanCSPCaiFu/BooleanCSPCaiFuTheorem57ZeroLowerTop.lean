module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossDiagonal

/-!
# The nonzero-top, zero-lower case of Cai–Fu Theorem 5.7

The two equal-state traces have ratios `d/2` and `1+d`.
A fourth-root first ratio yields a non-fourth-root second ratio,
except at the value producing the unit negative sign directly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] [CharZero K] {palette : Palette K 2}

private theorem one_add_nonFourth_of_halfFourth (d : K)
    (root : (d / 2) ^ 4 = 1) (notMinusTwo : d ≠ -2) :
    1 + d ≠ 0 ∧ (1 + d) ^ 4 ≠ 1 := by
  have two : (2 : K) ≠ 0 := by norm_num
  have square : (d / 2) ^ 2 = 1 ∨ (d / 2) ^ 2 = -1 := by
    apply sq_eq_one_iff.mp
    rwa [← pow_mul]
  rcases square with real | imag
  · rcases sq_eq_one_iff.mp real with positive | negative
    · have dValue : d = 2 := by simpa using (div_eq_iff two).mp positive
      norm_num [dValue]
    · have dValue : d = -2 := by simpa using (div_eq_iff two).mp negative
      exact (notMinusTwo dValue).elim
  · have dSquare : d ^ 2 = -(4 : K) := by
      calc
        _ = (d / 2 * 2) ^ 2 := by rw [div_mul_cancel₀ _ two]
        _ = _ := by rw [mul_pow, imag]; norm_num
    constructor
    · intro zero
      have negative : d = -1 := by linear_combination zero
      rw [negative] at dSquare
      norm_num at dSquare
    · intro fourth
      have expansion : (1 + d) ^ 4 = -(7 : K) - 12 * d := by
        calc
          _ = (1 + 2 * d + d ^ 2) ^ 2 := by ring
          _ = (-(3 : K) + 2 * d) ^ 2 := by rw [dSquare]; ring
          _ = 9 - 12 * d + 4 * d ^ 2 := by ring
          _ = _ := by rw [dSquare]; ring
      rw [expansion] at fourth
      have equation : (12 : K) * d = -8 := by linear_combination -fourth
      have dValue : d = -(2 / 3) := by
        apply mul_left_cancel₀ (show (12 : K) ≠ 0 by norm_num)
        rw [equation]
        norm_num
      rw [dValue] at dSquare
      norm_num at dSquare

/-- In the `b=1,c=0,d≠0` case, the two opposite equal-state traces
give an actual right non-fourth-root diagonal or the actual unit
negative sign. All coefficients stay in the original field. -/
theorem caiFuTheorem57ZeroLowerNonzeroTop_diagonalOrSign
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outerRight : source.sourceValue ![0,0,1,1] = 1)
    (outerLeft : source.sourceValue ![1,1,0,0] = 0)
    (topNonzero : source.sourceValue ![1,1,1,1] ≠ 0) :
    (∃ (cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) (scale ratio : K),
      scale ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0) ∨
    (∃ sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      ∀ x y : Fin 2, sign.sourceValue ![x,y] = if x = y then if x = 0 then 1 else -1 else 0) := by
  let d := source.sourceValue ![1,1,1,1]
  let first := PaletteFormalBoundary.attachOppositeBinaryCapLast 2 false source wire
  have firstValue (x y : Fin 2) :
      first.sourceValue ![x,y] = if x = y then if x = 0 then 2 else d else 0 := by
    dsimp only [first]
    rw [caiFuFourEqualityCapLast_value false source wire wireValue]
    fin_cases x <;> fin_cases y <;>
      simp [d, vacuum, outerRight, outerLeft, even ![0,1,0,0] (by decide),
        even ![1,0,0,0] (by decide), even ![0,1,1,1] (by decide), even ![1,0,1,1] (by decide)]
    norm_num
  let rotate := (source.rotateN 2).relabelColour (caiFuAllNegative_rotateWord 2 4)
  let second := PaletteFormalBoundary.attachOppositeBinaryCapLast 2 false rotate wire
  have turn (a b c d : Fin 2) : rotate.sourceValue ![a,b,c,d] = source.sourceValue ![c,d,a,b] := by
    dsimp only [rotate]
    rw [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN]
    congr 1
    funext i
    fin_cases i <;> rfl
  have secondValue (x y : Fin 2) :
      second.sourceValue ![x,y] = if x = y then if x = 0 then 1 else 1 + d else 0 := by
    dsimp only [second]
    rw [caiFuFourEqualityCapLast_value false rotate wire wireValue, turn, turn]
    fin_cases x <;> fin_cases y <;>
      simp [d, vacuum, outerRight, outerLeft, even ![0,0,0,1] (by decide),
        even ![0,0,1,0] (by decide), even ![1,1,0,1] (by decide), even ![1,1,1,0] (by decide)]
  have two : (2 : K) ≠ 0 := by norm_num
  by_cases root : (d / 2) ^ 4 = 1
  · by_cases minus : d = -2
    · refine Or.inr ⟨second, fun x y => ?_⟩
      rw [secondValue, minus]
      norm_num
    · obtain ⟨nonzero, nonFourth⟩ := one_add_nonFourth_of_halfFourth d root minus
      exact Or.inl ⟨second, 1, 1 + d, one_ne_zero, nonzero, nonFourth, by simpa using secondValue⟩
  · refine Or.inl ⟨first, 2, d / 2, two, div_ne_zero topNonzero two, root, fun x y => ?_⟩
    have times : 2 * (d / 2) = d := by rw [mul_comm, div_mul_cancel₀ _ two]
    rw [times]
    exact firstValue x y

end SymPlGH.Bridge
