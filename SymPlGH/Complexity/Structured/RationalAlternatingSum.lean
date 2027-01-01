module

public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic
public import SymPlGH.Complexity.Structured.RationalNaturalCast
public import SymPlGH.Complexity.TM2.NatParity

/-!
# Costed alternating sum of rational coefficients

The list itself pays for the number of terms. A standard binary-parity
machine chooses the sign of each physically enumerated entry. Rational
addition and the total numerator-to-natural map finish the evaluator.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Select the sign `(-1)^index` on one enumerated rational entry. -/
noncomputable def rationalAlternatingEntry :
    Program (ℕ × ℚ) ℚ
      (prodBitEncoding natBitEncoding ratBitEncoding)
      ratBitEncoding := by
  let source := prodBitEncoding natBitEncoding ratBitEncoding
  let index := projectFirst natBitEncoding ratBitEncoding
  let value := projectSecond natBitEncoding ratBitEncoding
  let parity := TM2NatParity.program.comp index
  let negative := rationalNegation.comp value
  exact (selectByBool ratBitEncoding).comp
    (parity.fanout (negative.fanout value))

/-- The program sends an index and a value to `value * (-1) ^ index`. -/
theorem rationalAlternatingEntry_run
    (index : ℕ) (value : ℚ) :
    rationalAlternatingEntry.run (index, value) =
      value * (-1 : ℚ) ^ index := by
  have hsign :
      (if index.bodd then -value else value) =
        value * (-1 : ℚ) ^ index := by
    rw [neg_one_pow_eq_pow_mod_two, Nat.mod_two_of_bodd]
    cases index.bodd <;> simp
  change (if TM2NatParity.program.run index then -value else value) = _
  change (if index.bodd then -value else value) = _
  exact hsign

end SymPlGH.Complexity.Structured
