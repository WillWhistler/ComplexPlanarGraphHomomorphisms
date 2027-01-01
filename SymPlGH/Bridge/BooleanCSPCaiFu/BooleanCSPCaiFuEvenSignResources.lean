module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenCopyReadout
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDiagonalConvolution

/-!
# The sign and paired one pin from a square root of minus one

Squaring the diagonal weight gives the normalized sign table.
The parity convolution gives the paired one pin. Both boundaries
are on the original right shore and record their exact scalars.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K] {palette : Palette K 2}
variable (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
variable (cap wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))

/-- Multiply two copies of the weighted diagonal using a right
equality wire to retain the original right boundary. -/
def caiFuEvenDiagonalSquare : PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  ((((caiFuActualEvenCopyDiagonal 2 cap eqFour wire).attachTwoPortAtFirst
    (caiFuEvenDiagonalCopyPair eqFour cap) (by decide)).attachTwoPortAtFirst wire
    (by decide))).relabelColour <| by
      funext i
      fin_cases i <;> rfl

private theorem pairAssignment (u v : Fin 2) :
    Fin.cons u (fun _ : Fin 1 => v) = (![u,v] : Fin 2 → Fin 2) := by
  funext i
  fin_cases i <;> rfl

private theorem pair_head (x u v : Fin 2) :
    Fin.cons x (Fin.tail ![u,v]) = (![x,v] : Fin 2 → Fin 2) := by
  funext i
  fin_cases i <;> rfl

/-- The diagonal square gadget is diagonal with the squares of the cap values on the diagonal. -/
theorem caiFuEvenDiagonalSquare_value
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (u v : Fin 2) :
    (caiFuEvenDiagonalSquare eqFour cap wire).sourceValue ![u,v] =
      if u = v then (cap.sourceValue ![u,u]) ^ 2 else 0 := by
  rw [caiFuEvenDiagonalSquare, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst, pair_head, pairAssignment,
    wireValue, caiFuActualEvenCopyDiagonal_value 2 cap eqFour wire eqValue wireValue,
    caiFuEvenDiagonalCopyPair_value eqFour cap eqValue]
  have uniform (bit : Fin 2) : (fun _ : Fin 2 => bit) = ![bit,bit] := by
    funext i
    fin_cases i <;> rfl
  fin_cases u <;> fin_cases v <;> simp [Fin.sum_univ_two, pow_two, uniform]

/-- The actual binary sign diagonal from a projective diagonal
whose coefficient ratio squares to minus one. -/
theorem caiFuEvenDiagonalSquare_sign
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (scale x : K) (first : cap.sourceValue ![0,0] = scale) (last : cap.sourceValue ![1,1] = scale * x)
    (square : x ^ 2 = -1) (u v : Fin 2) :
    (caiFuEvenDiagonalSquare eqFour cap wire).sourceValue ![u,v] =
      if u = v then scale ^ 2 * (if u = 0 then 1 else -1) else 0 := by
  rw [caiFuEvenDiagonalSquare_value eqFour cap wire eqValue wireValue]
  fin_cases u <;> fin_cases v <;> simp [first, last, mul_pow, square]

/-- The physical right resources in the square-root case of Lemma 4.1,
including nonvanishing scalar factors. -/
theorem caiFuActual_signAndDoubleOne_of_squareRoot
    [CharZero K]
    (parity : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (scale x : K) (scaleNonzero : scale ≠ 0)
    (first : cap.sourceValue ![0,0] = scale) (last : cap.sourceValue ![1,1] = scale * x)
    (square : x ^ 2 = -1) :
    ∃ sign doubleOne : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      scale ^ 2 ≠ 0 ∧ scale ^ 2 * (2 * x) ≠ 0 ∧
        (∀ u v : Fin 2, sign.sourceValue ![u,v] =
          if u = v then scale ^ 2 * (if u = 0 then 1 else -1) else 0) ∧
        (∀ u v : Fin 2, doubleOne.sourceValue ![u,v] =
          if u = 1 ∧ v = 1 then scale ^ 2 * (2 * x) else 0) := by
  have xNonzero : x ≠ 0 := by
    intro zero
    rw [zero] at square
    norm_num at square
  refine ⟨caiFuEvenDiagonalSquare eqFour cap wire, caiFuParityDiagonalConvolution eqFour cap parity,
    pow_ne_zero _ scaleNonzero, mul_ne_zero (pow_ne_zero _ scaleNonzero) (mul_ne_zero (by norm_num) xNonzero),
    caiFuEvenDiagonalSquare_sign eqFour cap wire eqValue wireValue scale x first last square,
    caiFuParityDiagonalConvolution_doubleOne eqFour cap parity eqValue parityValue scale x first last square⟩

end SymPlGH.Bridge
