module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenCopyReadout
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDiagonalConvolution

/-!
# Right diagonal resources with left parity gates

The parity convolution of a right diagonal has two left outputs.
Attaching a copy of the original right diagonal to each output
returns to the right shore. The factors of the right diagonal are
kept in the table and never treated as unit wires.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K] {palette : Palette K 2}
variable (parity : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
variable (cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false))

/-- A right-shore parity convolution using the original weighted
diagonal on each of the two exposed left ports. -/
def caiFuRightDiagonalFromLeftParity : PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  caiFuLeftBinaryDressedRight (caiFuParityConvolution true cap parity) cap

/-- With a cap `diag(scale, scale * x)`, the right diagonal from a left parity gadget is
    `diag(scale ^ 4 * (1 + x ^ 2), scale ^ 4 * 2 * x ^ 3)`. -/
theorem caiFuRightDiagonalFromLeftParity_value
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (scale x : K)
    (capValue : ∀ u v : Fin 2,
      cap.sourceValue ![u,v] = if u = v then (if u = 0 then scale else scale * x) else 0)
    (u v : Fin 2) :
    (caiFuRightDiagonalFromLeftParity parity cap).sourceValue ![u,v] =
      if u = v then scale ^ 4 * (if u = 0 then 1 + x ^ 2 else 2 * x ^ 3) else 0 := by
  let weight (bit : Fin 2) := if bit = 0 then scale else scale * x
  rw [caiFuRightDiagonalFromLeftParity, caiFuLeftBinaryDressedRight_value _ cap weight capValue,
    caiFuParityConvolution_value true cap parity weight capValue parityValue]
  fin_cases u <;> fin_cases v <;> simp [weight] <;> ring

/-- The imaginary diagonal yields both scaled right resources of
Lemma 4.1 with left EQᶜ₂ and EQᶜ₃. -/
theorem caiFuActual_signAndDoubleOne_of_leftParity
    [CharZero K]
    (copy : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (copyValue : ∀ u v : Fin 2, copy.sourceValue ![u,v] = if u = v then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (scale x : K) (scaleNonzero : scale ≠ 0)
    (capValue : ∀ u v : Fin 2,
      cap.sourceValue ![u,v] = if u = v then (if u = 0 then scale else scale * x) else 0)
    (square : x ^ 2 = -1) :
    ∃ sign doubleOne : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      scale ^ 2 ≠ 0 ∧ scale ^ 4 * (2 * x ^ 3) ≠ 0 ∧
        (∀ u v : Fin 2, sign.sourceValue ![u,v] =
          if u = v then scale ^ 2 * (if u = 0 then 1 else -1) else 0) ∧
        (∀ u v : Fin 2, doubleOne.sourceValue ![u,v] =
          if u = 1 ∧ v = 1 then scale ^ 4 * (2 * x ^ 3) else 0) := by
  have xNonzero : x ≠ 0 := by
    intro zero
    rw [zero] at square
    norm_num at square
  refine ⟨caiFuLeftBinaryDressedRight copy cap, caiFuRightDiagonalFromLeftParity parity cap,
    pow_ne_zero _ scaleNonzero,
    mul_ne_zero (pow_ne_zero _ scaleNonzero) (mul_ne_zero (by norm_num) (pow_ne_zero _ xNonzero)), ?_, ?_⟩
  · intro u v
    let weight (bit : Fin 2) := if bit = 0 then scale else scale * x
    rw [caiFuLeftBinaryDressedRight_value copy cap weight capValue, copyValue]
    fin_cases u <;> fin_cases v <;> simp [weight, pow_two]
    calc
      _ = scale ^ 2 * x ^ 2 := by ring
      _ = _ := by rw [square, mul_neg_one, pow_two]
  · intro u v
    rw [caiFuRightDiagonalFromLeftParity_value parity cap parityValue scale x capValue, square]
    fin_cases u <;> fin_cases v <;> simp

end SymPlGH.Bridge
