module

public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.IntegerAddition
public import Mathlib.Data.Int.Lemmas
public import Mathlib.Tactic

/-!
# Division by a fixed signed integer

The binary natural division machine supplies quotient and remainder of
the input magnitude. A bounded sign correction computes Lean's
Euclidean integer quotient and remainder for a fixed nonzero divisor.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH

/-- Quotient and nonnegative remainder for a signed magnitude divided
by a positive natural divisor. -/
def positiveSignedDivModParts
    (signed : Bool × ℕ) (divisor : ℕ) :
    ℤ × ℕ :=
  let quotient := signed.2 / divisor
  let remainder := signed.2 % divisor
  let borrow := signed.1 && decide (0 < remainder)
  (integerOfSignedMagnitude
      (signed.1, quotient + borrow.toNat),
    if borrow then divisor - remainder else remainder)

/-- The sign correction preserves the division equation and leaves a
remainder in the canonical Euclidean interval. -/
theorem positiveSignedDivModParts_correct
    (signed : Bool × ℕ) (divisor : ℕ)
    (hdivisor : 0 < divisor) :
    let result := positiveSignedDivModParts signed divisor
    (result.2 : ℤ) + (divisor : ℤ) * result.1 =
        integerOfSignedMagnitude signed ∧
      result.2 < divisor := by
  rcases signed with ⟨sign, magnitude⟩
  let quotient := magnitude / divisor
  let remainder := magnitude % divisor
  have hremainder : remainder < divisor :=
    Nat.mod_lt _ hdivisor
  have hdivision : remainder +
      divisor * quotient = magnitude :=
    Nat.mod_add_div magnitude divisor
  cases sign with
  | false =>
      simp only [positiveSignedDivModParts,
        Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Bool.toNat_false,
        Nat.add_zero,
        integerOfSignedMagnitude_ofNat]
      constructor
      · change ((magnitude % divisor : ℕ) : ℤ) +
          (divisor : ℤ) *
            ((magnitude / divisor : ℕ) : ℤ) =
              (magnitude : ℤ)
        simpa only [Nat.cast_add, Nat.cast_mul] using
          congrArg (fun n : ℕ => (n : ℤ))
            (Nat.mod_add_div magnitude divisor)
      · exact hremainder
  | true =>
      by_cases hzero : remainder = 0
      · have hnat : divisor * quotient = magnitude := by
          simpa [remainder, quotient, hzero] using
            Nat.mod_add_div magnitude divisor
        have hint : (divisor : ℤ) *
            (quotient : ℤ) = (magnitude : ℤ) := by
          exact_mod_cast hnat
        simp only [positiveSignedDivModParts,
          show magnitude % divisor = 0 from hzero,
          show ¬0 < (0 : ℕ) by omega,
          decide_false, Bool.true_and,
          Bool.toNat_false, Nat.add_zero,
          integerOfSignedMagnitude_true]
        constructor
        · simpa [quotient, mul_neg] using
            congrArg Neg.neg hint
        · simpa using hdivisor
      · have hpositive : 0 < remainder := by omega
        have hpositive' :
            0 < magnitude % divisor := hpositive
        have hle : remainder ≤ divisor :=
          Nat.le_of_lt hremainder
        have hdivisionZ :
            (remainder : ℤ) +
              (divisor : ℤ) * (quotient : ℤ) =
                (magnitude : ℤ) := by
          exact_mod_cast hdivision
        have hsub :
            ((divisor - remainder : ℕ) : ℤ) =
              (divisor : ℤ) - (remainder : ℤ) :=
          Nat.cast_sub hle
        have heq :
            ((divisor - remainder : ℕ) : ℤ) +
              (divisor : ℤ) *
                -((quotient + 1 : ℕ) : ℤ) =
                  -(magnitude : ℤ) := by
          rw [hsub]
          push_cast
          nlinarith [hdivisionZ]
        simp only [positiveSignedDivModParts,
          show decide (0 < magnitude % divisor) =
            true from decide_eq_true hpositive',
          Bool.true_and, Bool.toNat_true,
          ↓reduceIte,
          integerOfSignedMagnitude_true]
        constructor
        · exact heq
        · change divisor - remainder < divisor
          omega

/-- Total signed-integer quotient and Euclidean remainder obtained
from one natural binary division and a sign correction. -/
def fixedIntegerDivMod
    (divisor numerator : ℤ) : ℤ × ℤ :=
  let positive :=
    positiveSignedDivModParts
      (integerSignedMagnitude numerator)
      divisor.natAbs
  (if divisor < 0 then -positive.1 else positive.1,
    (positive.2 : ℤ))

/-- For a nonzero fixed divisor, the division routine returns Lean's integer quotient and
    remainder. -/
theorem fixedIntegerDivMod_correct
    (divisor : ℤ) (hdivisor : divisor ≠ 0)
    (numerator : ℤ) :
    fixedIntegerDivMod divisor numerator =
      (numerator / divisor, numerator % divisor) := by
  let magnitude := divisor.natAbs
  let positive :=
    positiveSignedDivModParts
      (integerSignedMagnitude numerator) magnitude
  have hmagnitude : 0 < magnitude :=
    Int.natAbs_pos.mpr hdivisor
  have hpositive :
      (positive.2 : ℤ) +
          (magnitude : ℤ) * positive.1 =
        numerator ∧
      positive.2 < magnitude := by
    simpa only [integerOfSignedMagnitude_signedMagnitude]
      using positiveSignedDivModParts_correct
        (integerSignedMagnitude numerator)
          magnitude hmagnitude
  have hbounded : 0 ≤ (positive.2 : ℤ) ∧
      (positive.2 : ℤ) < |divisor| := by
    constructor
    · exact Nat.cast_nonneg _
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast hpositive.2
  by_cases hnegative : divisor < 0
  · have hdivisorEq :
        divisor = -(magnitude : ℤ) := by
      rcases Int.natAbs_eq divisor with h | h
      · have hnonnegative : 0 ≤ divisor := by
          rw [h]
          exact Nat.cast_nonneg _
        omega
      · exact h
    have hidentity :
        (positive.2 : ℤ) +
            divisor * -positive.1 =
          numerator := by
      rw [hdivisorEq]
      nlinarith [hpositive.1]
    have hcorrect :=
      (Int.ediv_emod_unique'' hdivisor).2
        ⟨hidentity, hbounded.1, hbounded.2⟩
    simpa [fixedIntegerDivMod, positive,
      hnegative, Prod.mk.injEq] using
        And.intro hcorrect.1.symm hcorrect.2.symm

  · have hdivisorEq :
        divisor = (magnitude : ℤ) := by
      rcases Int.natAbs_eq divisor with h | h
      · exact h
      · have hnonpositive : divisor ≤ 0 := by
          rw [h]
          exact neg_nonpos.mpr (Nat.cast_nonneg _)
        have hpositiveDivisor : 0 < divisor := by
          omega
        omega
    have hidentity :
        (positive.2 : ℤ) +
            divisor * positive.1 =
          numerator := by
      rw [hdivisorEq]
      exact hpositive.1
    have hcorrect :=
      (Int.ediv_emod_unique'' hdivisor).2
        ⟨hidentity, hbounded.1, hbounded.2⟩
    simpa [fixedIntegerDivMod, positive,
      hnegative, Prod.mk.injEq] using
        And.intro hcorrect.1.symm hcorrect.2.symm


/-- One fixed nonzero signed divisor has a standard-TM2 exact
quotient/remainder program. Its output-size and time certificates are
inherited from binary natural division, signed-magnitude conversion,
addition, subtraction and fixed finite routing. -/
noncomputable def fixedIntegerDivModProgram
    (divisor : ℤ) (_hdivisor : divisor ≠ 0) :
    Program ℤ (ℤ × ℤ) intBitEncoding
      (prodBitEncoding intBitEncoding intBitEncoding) := by
  let signed := integerSignedMagnitudeProgram
  let sign :=
    (projectFirst boolBitEncoding natBitEncoding).comp
      signed
  let magnitude :=
    (projectSecond boolBitEncoding natBitEncoding).comp
      signed
  let positiveDivisor :=
    constant intBitEncoding natBitEncoding
      divisor.natAbs
  let naturalResult :=
    naturalDivMod.comp
      (magnitude.fanout positiveDivisor)
  let quotientMagnitude :=
    (projectFirst natBitEncoding natBitEncoding).comp
      naturalResult
  let remainderMagnitude :=
    (projectSecond natBitEncoding natBitEncoding).comp
      naturalResult
  let zero :=
    constant intBitEncoding natBitEncoding 0
  let remainderPositive :=
    lessThan.comp
      (zero.fanout remainderMagnitude)
  let boolAnd :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding
      (fun bits : Bool × Bool => bits.1 && bits.2)
  let borrow :=
    boolAnd.comp
      (sign.fanout remainderPositive)
  let borrowNat :=
    (ofFiniteDomain boolBitEncoding natBitEncoding
      Bool.toNat).comp borrow
  let correctedQuotientMagnitude :=
    add.comp (quotientMagnitude.fanout borrowNat)
  let positiveQuotient :=
    integerOfSignedMagnitudeProgram.comp
      (sign.fanout correctedQuotientMagnitude)
  let correctedRemainderMagnitude :=
    (selectByBool natBitEncoding).comp
      (borrow.fanout
        ((subtract.comp
          (positiveDivisor.fanout remainderMagnitude)).fanout
            remainderMagnitude))
  let signedQuotient :=
    if divisor < 0 then
      integerNegation.comp positiveQuotient
    else positiveQuotient
  let signedRemainder :=
    naturalToInteger.comp correctedRemainderMagnitude
  exact (signedQuotient.fanout signedRemainder).transport
    (fixedIntegerDivMod divisor)
    (by
      intro numerator
      by_cases hnegative : divisor < 0 <;>
        simp [fixedIntegerDivMod, hnegative,
        positiveSignedDivModParts,
        signedQuotient, signedRemainder,
        correctedRemainderMagnitude,
        positiveQuotient,
        correctedQuotientMagnitude,
        borrowNat, borrow, boolAnd,
        remainderPositive, zero,
        remainderMagnitude, quotientMagnitude,
        naturalResult, positiveDivisor,
        magnitude, sign, signed])

/-- The program for a fixed nonzero divisor returns Lean's integer quotient and remainder of its
    input. -/
@[simp] theorem fixedIntegerDivModProgram_run
    (divisor : ℤ) (hdivisor : divisor ≠ 0)
    (numerator : ℤ) :
    (fixedIntegerDivModProgram divisor hdivisor).run
      numerator =
        (numerator / divisor, numerator % divisor) := by
  rw [show
      (fixedIntegerDivModProgram divisor hdivisor).run
        numerator = fixedIntegerDivMod divisor numerator
      from rfl,
    fixedIntegerDivMod_correct divisor hdivisor]

/-- Projecting the first component gives the integer quotient as a
standard-TM2 program with a fixed signed divisor. -/
noncomputable def fixedIntegerQuotientProgram
    (divisor : ℤ) (hdivisor : divisor ≠ 0) :
    Program ℤ ℤ intBitEncoding intBitEncoding :=
  (projectFirst intBitEncoding intBitEncoding).comp
    (fixedIntegerDivModProgram divisor hdivisor)

/-- The program for a fixed nonzero divisor returns Lean's integer quotient of its input. -/
@[simp] theorem fixedIntegerQuotientProgram_run
    (divisor : ℤ) (hdivisor : divisor ≠ 0)
    (numerator : ℤ) :
    (fixedIntegerQuotientProgram divisor hdivisor).run
      numerator = numerator / divisor := by
  simp [fixedIntegerQuotientProgram]

end SymPlGH.Complexity.Structured
