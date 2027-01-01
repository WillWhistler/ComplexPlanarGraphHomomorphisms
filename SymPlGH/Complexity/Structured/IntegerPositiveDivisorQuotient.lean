module

public import SymPlGH.Complexity.Structured.FixedIntegerDivision
public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Source-paid quotient by a variable positive natural divisor

The divisor is part of the physical input word. A signed-magnitude
numerator is divided by the natural binary long-division machine;
a nonzero remainder on a negative input lowers the quotient by one.
The run theorem uses a positive divisor, as supplied by canonical
rational denominators and powers of two.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev IntegerPositiveDivisorQuotient.I := intBitEncoding
open IntegerPositiveDivisorQuotient
abbrev IntegerPositiveDivisorQuotient.N := natBitEncoding
abbrev IntegerPositiveDivisorQuotient.B := boolBitEncoding
abbrev IntegerPositiveDivisorQuotient.Input := prodBitEncoding I N

/-- Exact Euclidean signed quotient for a physically supplied
natural divisor. The zero-divisor behavior is total. -/
noncomputable def integerPositiveDivisorQuotientProgram :
    Program (ℤ × ℕ) ℤ Input I := by
  let numerator := projectFirst I N
  let divisor := projectSecond I N
  let signed := integerSignedMagnitudeProgram.comp numerator
  let sign := (projectFirst B N).comp signed
  let magnitude := (projectSecond B N).comp signed
  let naturalResult := naturalDivMod.comp
    (magnitude.fanout divisor)
  let quotientMagnitude :=
    (projectFirst N N).comp naturalResult
  let remainderMagnitude :=
    (projectSecond N N).comp naturalResult
  let zero := constant Input N 0
  let remainderPositive := lessThan.comp
    (zero.fanout remainderMagnitude)
  let boolAnd := ofFiniteDomain
    (prodBitEncoding B B) B
    (fun bits : Bool × Bool => bits.1 && bits.2)
  let borrow := boolAnd.comp
    (sign.fanout remainderPositive)
  let borrowNat :=
    (ofFiniteDomain B N Bool.toNat).comp borrow
  let correctedMagnitude := add.comp
    (quotientMagnitude.fanout borrowNat)
  exact
    (integerOfSignedMagnitudeProgram.comp
      (sign.fanout correctedMagnitude)).transport
        (fun input =>
          (positiveSignedDivModParts
            (integerSignedMagnitude input.1) input.2).1)
        (by
          rintro ⟨value, divisorValue⟩
          simp [positiveSignedDivModParts,
            correctedMagnitude, borrowNat, borrow,
            boolAnd, remainderPositive, zero,
            remainderMagnitude, quotientMagnitude,
            naturalResult, magnitude, sign, signed,
            numerator, divisor])

/-- The program returns the quotient of an integer by a natural divisor, computed from its
    sign-and-magnitude form. -/
@[simp] theorem integerPositiveDivisorQuotientProgram_run
    (value : ℤ) (divisor : ℕ) :
    integerPositiveDivisorQuotientProgram.run
        (value, divisor) =
      (positiveSignedDivModParts
        (integerSignedMagnitude value) divisor).1 := rfl

/-- On positive divisors the source-paid quotient is Lean's
Euclidean integer quotient, including negative numerators. -/
theorem integerPositiveDivisorQuotientProgram_correct
    (value : ℤ) (divisor : ℕ)
    (hdivisor : 0 < divisor) :
    integerPositiveDivisorQuotientProgram.run
        (value, divisor) =
      value / (divisor : ℤ) := by
  rw [integerPositiveDivisorQuotientProgram_run]
  have hnonzero : (divisor : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hdivisor)
  have hfixed :=
    fixedIntegerDivMod_correct
      (divisor : ℤ) hnonzero value
  have hnotneg : ¬ (divisor : ℤ) < 0 := by
    exact not_lt.mpr (Int.natCast_nonneg divisor)
  have hnatAbs : (divisor : ℤ).natAbs = divisor := by
    simp
  have hfirst := congrArg Prod.fst hfixed
  simpa only [fixedIntegerDivMod, hnotneg,
    ↓reduceIte, hnatAbs] using hfirst

end SymPlGH.Complexity.Structured
